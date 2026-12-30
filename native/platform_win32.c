// BloodDesk Win32 native capture, input injection, and clipboard shim.
// Fast path: DXGI Desktop Duplication GPU capture (1-4 ms on 3440x1440, 0-copy on idle frames)
// + 1 ms multimedia timer precision (timeBeginPeriod) + 64-bit SWAR BGRA->RGBA swizzle.
// Automatic fallback: persistent GDI DIB section (zero steady-state OS allocations).

#define WIN32_LEAN_AND_MEAN
#define COBJMACROS
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
#include <wtsapi32.h>
#include <bcrypt.h>
#include <mmsystem.h>
#include <d3d11.h>
#include <dxgi1_2.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <errno.h>

// ---- Persistent GDI fallback state ----
static HDC     g_mem_dc   = NULL;
static HBITMAP g_dib      = NULL;
static HGDIOBJ g_old_bmp  = NULL;
static void   *g_bits     = NULL;
static int     g_cached_w = 0;
static int     g_cached_h = 0;
static int     g_dpi_init = 0;

// ---- Multi-monitor registry ----
static RECT    g_mons[16];
static int     g_mon_count = 0;
static int     g_mon_idx   = 0;

static BOOL CALLBACK enum_mon_cb(HMONITOR hmon, HDC hdc, LPRECT lprc, LPARAM data) {
    (void)hmon; (void)hdc; (void)data;
    if (lprc && g_mon_count < 16) {
        g_mons[g_mon_count++] = *lprc;
    }
    return TRUE;
}

static void refresh_monitors(void) {
    g_mon_count = 0;
    EnumDisplayMonitors(NULL, NULL, enum_mon_cb, 0);
    if (g_mon_count == 0) {
        g_mons[0].left = 0;
        g_mons[0].top = 0;
        g_mons[0].right = GetSystemMetrics(SM_CXSCREEN);
        g_mons[0].bottom = GetSystemMetrics(SM_CYSCREEN);
        g_mon_count = 1;
    }
    if (g_mon_idx < 0 || g_mon_idx >= g_mon_count) g_mon_idx = 0;
}

static void active_mon_rect(RECT *out) {
    if (g_mon_count == 0) refresh_monitors();
    *out = g_mons[g_mon_idx];
}

// ---- DXGI Desktop Duplication GPU state ----
static int                     g_dxgi_tried   = 0;
static int                     g_dxgi_active  = 0;
static int                     g_dxgi_has_img = 0;
static int                     g_dxgi_gpu_has_img = 0;
static const uint8_t          *g_dxgi_rgba_dst = NULL;
static int                     g_dxgi_rgba_valid = 0;
static ID3D11Device           *g_d3d_dev      = NULL;
static ID3D11DeviceContext    *g_d3d_ctx      = NULL;
static IDXGIOutputDuplication *g_dupl         = NULL;
static ID3D11Texture2D        *g_staging      = NULL;
static ID3D11Texture2D        *g_gpu_copy     = NULL;
static int                     g_dxgi_w       = 0;
static int                     g_dxgi_h       = 0;

static const GUID BD_PLAT_IID_ID3D10Multithread = {
    0x9b7e4e00, 0x342c, 0x4106, {0xa1, 0x9f, 0x4f, 0x27, 0x04, 0xf6, 0x89, 0xf0}
};

// Shared capture generation counter read by h264_win32.c to skip RGBA->NV12 when desktop + cursor are idle.
uint64_t g_bd_d3d_dev_gen = 0;
uint64_t g_bd_win_frame_gen = 0;

// ---- Software cursor composite (saved background prevents trails on partial DXGI dirty updates) ----
#define BD_CUR_W 12
#define BD_CUR_H 18
static int     g_cur_saved = 0;
static int     g_cur_x     = 0;
static int     g_cur_y     = 0;
static int     g_cur_sw    = 0;
static int     g_cur_sh    = 0;
static uint8_t g_cur_bg[BD_CUR_W * BD_CUR_H * 4];

// 12x18 crisp standard white/black pointer sprite: 0=transparent, 1=black outline, 2=white fill
static const uint8_t BD_CUR_MASK[BD_CUR_H][BD_CUR_W] = {
    {1,0,0,0,0,0,0,0,0,0,0,0},
    {1,1,0,0,0,0,0,0,0,0,0,0},
    {1,2,1,0,0,0,0,0,0,0,0,0},
    {1,2,2,1,0,0,0,0,0,0,0,0},
    {1,2,2,2,1,0,0,0,0,0,0,0},
    {1,2,2,2,2,1,0,0,0,0,0,0},
    {1,2,2,2,2,2,1,0,0,0,0,0},
    {1,2,2,2,2,2,2,1,0,0,0,0},
    {1,2,2,2,2,2,2,2,1,0,0,0},
    {1,2,2,2,2,2,2,2,2,1,0,0},
    {1,2,2,2,2,2,2,2,2,2,1,0},
    {1,2,2,2,2,2,1,1,1,1,1,1},
    {1,2,2,1,2,2,1,0,0,0,0,0},
    {1,2,1,0,1,2,2,1,0,0,0,0},
    {1,1,0,0,1,2,2,1,0,0,0,0},
    {1,0,0,0,0,1,2,2,1,0,0,0},
    {0,0,0,0,0,1,2,2,1,0,0,0},
    {0,0,0,0,0,0,1,1,0,0,0,0},
};

static void cursor_restore(uint8_t *dst, int w, int h) {
    if (!g_cur_saved) return;
    size_t stride = (size_t)w * 4u;
    for (int dy = 0; dy < g_cur_sh; dy++) {
        int y = g_cur_y + dy;
        if (y < 0 || y >= h) continue;
        memcpy(dst + (size_t)y * stride + (size_t)g_cur_x * 4u,
               g_cur_bg + (size_t)dy * (size_t)g_cur_sw * 4u,
               (size_t)g_cur_sw * 4u);
    }
    g_cur_saved = 0;
}

static void cursor_draw(uint8_t *dst, int w, int h) {
    CURSORINFO ci;
    ci.cbSize = sizeof(ci);
    if (!GetCursorInfo(&ci) || !(ci.flags & CURSOR_SHOWING)) return;
    RECT mr;
    active_mon_rect(&mr);
    int cx = ci.ptScreenPos.x - mr.left;
    int cy = ci.ptScreenPos.y - mr.top;
    if (cx < 0 || cy < 0 || cx >= w || cy >= h) return;

    int sw = (cx + BD_CUR_W <= w) ? BD_CUR_W : (w - cx);
    int sh = (cy + BD_CUR_H <= h) ? BD_CUR_H : (h - cy);
    if (sw <= 0 || sh <= 0) return;

    size_t stride = (size_t)w * 4u;
    for (int dy = 0; dy < sh; dy++) {
        uint8_t *row = dst + (size_t)(cy + dy) * stride + (size_t)cx * 4u;
        memcpy(g_cur_bg + (size_t)dy * (size_t)sw * 4u, row, (size_t)sw * 4u);
        for (int dx = 0; dx < sw; dx++) {
            uint8_t m = BD_CUR_MASK[dy][dx];
            if (m == 1) {
                row[dx * 4] = 12; row[dx * 4 + 1] = 12; row[dx * 4 + 2] = 14; row[dx * 4 + 3] = 255;
            } else if (m == 2) {
                row[dx * 4] = 252; row[dx * 4 + 1] = 252; row[dx * 4 + 2] = 254; row[dx * 4 + 3] = 255;
            }
        }
    }
    g_cur_x = cx; g_cur_y = cy; g_cur_sw = sw; g_cur_sh = sh; g_cur_saved = 1;
}

static void ensure_dpi_and_timer(void) {
    if (!g_dpi_init) {
        SetProcessDPIAware();
        timeBeginPeriod(1); // Drops Windows Sleep/Clock granularity from 15.6 ms -> 1.0 ms.
        g_dpi_init = 1;
    }
}

static void swizzle_bgra_to_rgba_row(const uint8_t *restrict src_row, uint8_t *restrict dst_row, int w) {
    const uint64_t *restrict src64 = (const uint64_t *)src_row;
    uint64_t *restrict dst64 = (uint64_t *)dst_row;
    int pairs = w >> 1;
    for (int i = 0; i < pairs; i++) {
        uint64_t v = src64[i];
        uint64_t rb = ((v & 0x00FF000000FF0000ull) >> 16)
                    | ((v & 0x000000FF000000FFull) << 16);
        uint64_t g  = (v & 0x0000FF000000FF00ull);
        dst64[i] = rb | g | 0xFF000000FF000000ull;
    }
    if (w & 1) {
        uint32_t px = ((const uint32_t *)src_row)[w - 1];
        ((uint32_t *)dst_row)[w - 1] =
            ((px & 0x00FF0000u) >> 16) | (px & 0x0000FF00u) | ((px & 0x000000FFu) << 16) | 0xFF000000u;
    }
}

static void dxgi_shutdown(void) {
    if (g_gpu_copy){ ID3D11Texture2D_Release(g_gpu_copy); g_gpu_copy = NULL; }
    if (g_staging) { ID3D11Texture2D_Release(g_staging); g_staging = NULL; }
    if (g_dupl)    { IDXGIOutputDuplication_Release(g_dupl); g_dupl = NULL; }
    if (g_d3d_ctx) { ID3D11DeviceContext_Release(g_d3d_ctx); g_d3d_ctx = NULL; }
    if (g_d3d_dev) { ID3D11Device_Release(g_d3d_dev); g_d3d_dev = NULL; }
    g_dxgi_active = 0;
    g_dxgi_has_img = 0;
    g_dxgi_gpu_has_img = 0;
    g_dxgi_rgba_dst = NULL;
    g_dxgi_rgba_valid = 0;
    g_dxgi_w = 0;
    g_dxgi_h = 0;
}

static int dxgi_try_init(void) {
    return 0; /* PATCH: force GDI capture - DXGI duplication returns black frames on this tablet (AMD/Win11 26300) */
    if (g_dxgi_active) return 1;
    if (g_dxgi_tried) return 0;
    g_dxgi_tried = 1;

    D3D_FEATURE_LEVEL levels[] = { D3D_FEATURE_LEVEL_11_0, D3D_FEATURE_LEVEL_10_1 };
    D3D_FEATURE_LEVEL got_level;
    RECT want_mr;
    active_mon_rect(&want_mr);

    // Enumerate ALL DXGI hardware adapters & outputs so hybrid-GPU laptops (Intel/AMD iGPU + NVIDIA dGPU)
    // bind D3D11 to the exact adapter driving the active monitor instead of falling back to GDI!
    IDXGIAdapter1 *chosen_adapter = NULL;
    IDXGIOutput   *chosen_output  = NULL;
    IDXGIAdapter1 *fallback_adapter = NULL;
    IDXGIOutput   *fallback_output  = NULL;
    int attached_seen = 0;

    IDXGIFactory1 *factory = NULL;
    if (SUCCEEDED(CreateDXGIFactory1(&IID_IDXGIFactory1, (void **)&factory)) && factory) {
        for (UINT ai = 0; !chosen_output; ai++) {
            IDXGIAdapter1 *adp = NULL;
            if (IDXGIFactory1_EnumAdapters1(factory, ai, &adp) == DXGI_ERROR_NOT_FOUND || !adp) break;
            DXGI_ADAPTER_DESC1 adesc;
            memset(&adesc, 0, sizeof(adesc));
            IDXGIAdapter1_GetDesc1(adp, &adesc);
            if (adesc.Flags & DXGI_ADAPTER_FLAG_SOFTWARE) {
                IDXGIAdapter1_Release(adp);
                continue;
            }
            for (UINT oi = 0; !chosen_output; oi++) {
                IDXGIOutput *out = NULL;
                if (IDXGIAdapter1_EnumOutputs(adp, oi, &out) == DXGI_ERROR_NOT_FOUND || !out) break;
                DXGI_OUTPUT_DESC odesc;
                memset(&odesc, 0, sizeof(odesc));
                if (SUCCEEDED(IDXGIOutput_GetDesc(out, &odesc)) && odesc.AttachedToDesktop) {
                    int rect_match = (odesc.DesktopCoordinates.left == want_mr.left &&
                                      odesc.DesktopCoordinates.top == want_mr.top &&
                                      odesc.DesktopCoordinates.right == want_mr.right &&
                                      odesc.DesktopCoordinates.bottom == want_mr.bottom);
                    if (rect_match) {
                        IDXGIAdapter1_AddRef(adp);
                        chosen_adapter = adp;
                        chosen_output = out;
                        break;
                    }
                    if (!fallback_output || attached_seen == g_mon_idx) {
                        if (fallback_output) IDXGIOutput_Release(fallback_output);
                        if (fallback_adapter) IDXGIAdapter1_Release(fallback_adapter);
                        IDXGIAdapter1_AddRef(adp);
                        IDXGIOutput_AddRef(out);
                        fallback_adapter = adp;
                        fallback_output = out;
                    }
                    attached_seen++;
                }
                IDXGIOutput_Release(out);
            }
            IDXGIAdapter1_Release(adp);
        }
        IDXGIFactory1_Release(factory);
    }

    if (!chosen_output && fallback_output) {
        chosen_adapter = fallback_adapter;
        chosen_output = fallback_output;
        fallback_adapter = NULL;
        fallback_output = NULL;
    }
    if (fallback_output) IDXGIOutput_Release(fallback_output);
    if (fallback_adapter) IDXGIAdapter1_Release(fallback_adapter);

    // Enable VIDEO_SUPPORT + BGRA_SUPPORT + multithread protection so DXGI capture shares VRAM zero-copy with GPU NVENC/QSV/AMF!
    UINT dev_flags = D3D11_CREATE_DEVICE_VIDEO_SUPPORT | D3D11_CREATE_DEVICE_BGRA_SUPPORT;
    HRESULT hr;
    if (chosen_adapter && chosen_output) {
        hr = D3D11CreateDevice(
            (IDXGIAdapter *)chosen_adapter, D3D_DRIVER_TYPE_UNKNOWN, NULL, dev_flags,
            levels, 2, D3D11_SDK_VERSION,
            &g_d3d_dev, &got_level, &g_d3d_ctx);
        if (FAILED(hr)) {
            hr = D3D11CreateDevice(
                (IDXGIAdapter *)chosen_adapter, D3D_DRIVER_TYPE_UNKNOWN, NULL, D3D11_CREATE_DEVICE_BGRA_SUPPORT,
                levels, 2, D3D11_SDK_VERSION,
                &g_d3d_dev, &got_level, &g_d3d_ctx);
        }
        IDXGIAdapter1_Release(chosen_adapter);
        chosen_adapter = NULL;
    } else {
        if (chosen_adapter) { IDXGIAdapter1_Release(chosen_adapter); chosen_adapter = NULL; }
        hr = D3D11CreateDevice(
            NULL, D3D_DRIVER_TYPE_HARDWARE, NULL, dev_flags,
            levels, 2, D3D11_SDK_VERSION,
            &g_d3d_dev, &got_level, &g_d3d_ctx);
        if (FAILED(hr)) {
            hr = D3D11CreateDevice(
                NULL, D3D_DRIVER_TYPE_HARDWARE, NULL, D3D11_CREATE_DEVICE_BGRA_SUPPORT,
                levels, 2, D3D11_SDK_VERSION,
                &g_d3d_dev, &got_level, &g_d3d_ctx);
        }
    }
    if (FAILED(hr) || !g_d3d_dev || !g_d3d_ctx) {
        if (chosen_output) IDXGIOutput_Release(chosen_output);
        dxgi_shutdown();
        return 0;
    }
    ID3D10Multithread *mt = NULL;
    if (SUCCEEDED(ID3D11Device_QueryInterface(g_d3d_dev, &BD_PLAT_IID_ID3D10Multithread, (void **)&mt)) && mt) {
        ID3D10Multithread_SetMultithreadProtected(mt, TRUE);
        ID3D10Multithread_Release(mt);
    }

    IDXGIOutput *output = chosen_output;
    if (!output) {
        IDXGIDevice *dxgi_dev = NULL;
        hr = ID3D11Device_QueryInterface(g_d3d_dev, &IID_IDXGIDevice, (void **)&dxgi_dev);
        if (FAILED(hr) || !dxgi_dev) { dxgi_shutdown(); return 0; }
        IDXGIAdapter *adapter = NULL;
        hr = IDXGIDevice_GetAdapter(dxgi_dev, &adapter);
        IDXGIDevice_Release(dxgi_dev);
        if (FAILED(hr) || !adapter) { dxgi_shutdown(); return 0; }
        hr = IDXGIAdapter_EnumOutputs(adapter, (UINT)g_mon_idx, &output);
        if (FAILED(hr) || !output) hr = IDXGIAdapter_EnumOutputs(adapter, 0, &output);
        IDXGIAdapter_Release(adapter);
        if (FAILED(hr) || !output) { dxgi_shutdown(); return 0; }
    }

    IDXGIOutput1 *output1 = NULL;
    hr = IDXGIOutput_QueryInterface(output, &IID_IDXGIOutput1, (void **)&output1);
    IDXGIOutput_Release(output);
    if (FAILED(hr) || !output1) { dxgi_shutdown(); return 0; }

    hr = IDXGIOutput1_DuplicateOutput(output1, (IUnknown *)g_d3d_dev, &g_dupl);
    IDXGIOutput1_Release(output1);
    if (FAILED(hr) || !g_dupl) { dxgi_shutdown(); return 0; }

    DXGI_OUTDUPL_DESC desc;
    IDXGIOutputDuplication_GetDesc(g_dupl, &desc);
    g_dxgi_w = (int)desc.ModeDesc.Width;
    g_dxgi_h = (int)desc.ModeDesc.Height;
    if (g_dxgi_w <= 0 || g_dxgi_h <= 0) { dxgi_shutdown(); return 0; }

    D3D11_TEXTURE2D_DESC td;
    memset(&td, 0, sizeof(td));
    td.Width = (UINT)g_dxgi_w;
    td.Height = (UINT)g_dxgi_h;
    td.MipLevels = 1;
    td.ArraySize = 1;
    td.Format = DXGI_FORMAT_B8G8R8A8_UNORM;
    td.SampleDesc.Count = 1;
    td.Usage = D3D11_USAGE_STAGING;
    td.CPUAccessFlags = D3D11_CPU_ACCESS_READ;

    hr = ID3D11Device_CreateTexture2D(g_d3d_dev, &td, NULL, &g_staging);
    if (FAILED(hr) || !g_staging) { dxgi_shutdown(); return 0; }

    // VRAM-only copy for 100% zero-copy GPU VideoProcessor BGRA->NV12->NVENC (0 bytes cross PCIe!).
    D3D11_TEXTURE2D_DESC gd;
    memset(&gd, 0, sizeof(gd));
    gd.Width = (UINT)g_dxgi_w;
    gd.Height = (UINT)g_dxgi_h;
    gd.MipLevels = 1;
    gd.ArraySize = 1;
    gd.Format = DXGI_FORMAT_B8G8R8A8_UNORM;
    gd.SampleDesc.Count = 1;
    gd.Usage = D3D11_USAGE_DEFAULT;
    gd.BindFlags = D3D11_BIND_SHADER_RESOURCE | D3D11_BIND_RENDER_TARGET;
    if (FAILED(ID3D11Device_CreateTexture2D(g_d3d_dev, &gd, NULL, &g_gpu_copy))) {
        gd.BindFlags = 0;
        ID3D11Device_CreateTexture2D(g_d3d_dev, &gd, NULL, &g_gpu_copy);
    }

    g_dxgi_active = 1;
    g_bd_d3d_dev_gen++;
    return 1;
}

ID3D11Device *bd_win_dxgi_get_device(void) {
    ensure_dpi_and_timer();
    if (!dxgi_try_init()) return NULL;
    return g_d3d_dev;
}

// 100% Zero-Copy VRAM DXGI capture for GPU VideoProcessor -> NVENC/QSV/AMF (0 PCIe readback, ~0.04 ms!).
// Returns: 1 = VRAM texture passed to cb, 0 = desktop & cursor idle, <0 = DXGI unavailable.
int32_t bd_win_dxgi_read_gpu(
    int32_t (*cb)(ID3D11Device *dev, ID3D11DeviceContext *ctx, ID3D11Texture2D *tex,
                  uint32_t w, uint32_t h, int32_t cur_x, int32_t cur_y, int32_t cur_vis, void *ud),
    void *ud,
    int32_t force_read
) {
    ensure_dpi_and_timer();
    if (!cb || !dxgi_try_init() || !g_gpu_copy) return -1;

    CURSORINFO ci;
    ci.cbSize = sizeof(ci);
    int cur_vis = GetCursorInfo(&ci) && (ci.flags & CURSOR_SHOWING);
    RECT mr;
    active_mon_rect(&mr);
    int cur_x = cur_vis ? (int)(ci.ptScreenPos.x - mr.left) : -1;
    int cur_y = cur_vis ? (int)(ci.ptScreenPos.y - mr.top) : -1;
    static int s_glast_cx = -9999, s_glast_cy = -9999, s_glast_cv = -1;
    int cur_moved = (cur_vis != s_glast_cv) || (cur_vis && (cur_x != s_glast_cx || cur_y != s_glast_cy));

    DXGI_OUTDUPL_FRAME_INFO info;
    IDXGIResource *res = NULL;
    UINT timeout_ms = g_dxgi_gpu_has_img ? 0u : 16u;
    HRESULT hr = IDXGIOutputDuplication_AcquireNextFrame(g_dupl, timeout_ms, &info, &res);

    if (hr == DXGI_ERROR_WAIT_TIMEOUT) {
        if (!g_dxgi_gpu_has_img) return -1;
        if (!force_read && !cur_moved) return 0;
        int32_t rc = cb(g_d3d_dev, g_d3d_ctx, g_gpu_copy, (uint32_t)g_dxgi_w, (uint32_t)g_dxgi_h, cur_x, cur_y, cur_vis, ud);
        s_glast_cx = cur_x; s_glast_cy = cur_y; s_glast_cv = cur_vis;
        if (cur_moved) g_bd_win_frame_gen++;
        return rc >= 0 ? 1 : rc;
    }

    if (FAILED(hr) || !res) {
        if (hr == DXGI_ERROR_ACCESS_LOST) {
            dxgi_shutdown();
            g_dxgi_tried = 0;
            g_cur_saved = 0;
        }
        return -1;
    }

    if (g_dxgi_gpu_has_img && info.LastPresentTime.QuadPart == 0) {
        IDXGIResource_Release(res);
        IDXGIOutputDuplication_ReleaseFrame(g_dupl);
        if (!force_read && !cur_moved) return 0;
        int32_t rc = cb(g_d3d_dev, g_d3d_ctx, g_gpu_copy, (uint32_t)g_dxgi_w, (uint32_t)g_dxgi_h, cur_x, cur_y, cur_vis, ud);
        s_glast_cx = cur_x; s_glast_cy = cur_y; s_glast_cv = cur_vis;
        if (cur_moved) g_bd_win_frame_gen++;
        return rc >= 0 ? 1 : rc;
    }

    ID3D11Texture2D *tex = NULL;
    hr = IDXGIResource_QueryInterface(res, &IID_ID3D11Texture2D, (void **)&tex);
    IDXGIResource_Release(res);
    if (FAILED(hr) || !tex) {
        IDXGIOutputDuplication_ReleaseFrame(g_dupl);
        return -1;
    }

    // Pure VRAM-to-VRAM GPU copy (0 PCIe traffic!)
    ID3D11DeviceContext_CopyResource(g_d3d_ctx, (ID3D11Resource *)g_gpu_copy, (ID3D11Resource *)tex);
    ID3D11Texture2D_Release(tex);
    IDXGIOutputDuplication_ReleaseFrame(g_dupl);

    g_dxgi_gpu_has_img = 1;
    g_dxgi_has_img = 0;     // g_staging is now behind g_gpu_copy; dxgi_capture_rgba syncs from g_gpu_copy if RAW mode activates!
    g_dxgi_rgba_valid = 0;
    int32_t rc = cb(g_d3d_dev, g_d3d_ctx, g_gpu_copy, (uint32_t)g_dxgi_w, (uint32_t)g_dxgi_h, cur_x, cur_y, cur_vis, ud);
    s_glast_cx = cur_x; s_glast_cy = cur_y; s_glast_cv = cur_vis;
    g_bd_win_frame_gen++;
    return rc >= 0 ? 1 : rc;
}

// Returns >0 on success (bytes written), 0 if DXGI timed out on idle desktop (dst untouched!), <0 on fatal fallback.
static int32_t dxgi_capture_rgba(uint8_t *dst, size_t dst_cap, uint32_t *out_w, uint32_t *out_h) {
    if (!dxgi_try_init()) return -1;
    size_t need = (size_t)g_dxgi_w * (size_t)g_dxgi_h * 4u;
    if (out_w) *out_w = (uint32_t)g_dxgi_w;
    if (out_h) *out_h = (uint32_t)g_dxgi_h;
    if (!dst || dst_cap < need) return -2;

    DXGI_OUTDUPL_FRAME_INFO info;
    IDXGIResource *res = NULL;
    // Track whether `dst` already matches `g_staging`; fresh/reallocated buffers (e.g. H.264 -> RAW switch) need a full swizzle.
    int need_full = (!g_dxgi_rgba_valid || g_dxgi_rgba_dst != dst);
    // Wait up to 16 ms for initial GPU frame, 0 ms non-blocking poll afterwards.
    UINT timeout_ms = (g_dxgi_has_img || g_dxgi_gpu_has_img) ? 0u : 16u;
    HRESULT hr = IDXGIOutputDuplication_AcquireNextFrame(g_dupl, timeout_ms, &info, &res);
    if (hr == DXGI_ERROR_WAIT_TIMEOUT) {
        if (g_dxgi_has_img || g_dxgi_gpu_has_img) {
            if (!g_dxgi_has_img && g_dxgi_gpu_has_img && g_gpu_copy) {
                ID3D11DeviceContext_CopyResource(g_d3d_ctx, (ID3D11Resource *)g_staging, (ID3D11Resource *)g_gpu_copy);
                g_dxgi_has_img = 1;
                need_full = 1;
            }
            if (need_full) {
                D3D11_MAPPED_SUBRESOURCE mapped;
                hr = ID3D11DeviceContext_Map(g_d3d_ctx, (ID3D11Resource *)g_staging, 0, D3D11_MAP_READ, 0, &mapped);
                if (FAILED(hr) || !mapped.pData) return -1;
                const uint8_t *src_base = (const uint8_t *)mapped.pData;
                size_t dst_stride = (size_t)g_dxgi_w * 4u;
                for (int y = 0; y < g_dxgi_h; y++) {
                    swizzle_bgra_to_rgba_row(src_base + (size_t)y * mapped.RowPitch, dst + (size_t)y * dst_stride, g_dxgi_w);
                }
                ID3D11DeviceContext_Unmap(g_d3d_ctx, (ID3D11Resource *)g_staging, 0);
                g_cur_saved = 0;
                cursor_draw(dst, g_dxgi_w, g_dxgi_h);
                g_dxgi_rgba_dst = dst;
                g_dxgi_rgba_valid = 1;
                g_bd_win_frame_gen++;
                return (int32_t)need;
            }
            // Desktop pixels unchanged — only redraw cursor & bump generation if cursor actually moved!
            CURSORINFO ci;
            ci.cbSize = sizeof(ci);
            int showing = GetCursorInfo(&ci) && (ci.flags & CURSOR_SHOWING);
            RECT mr;
            active_mon_rect(&mr);
            int cx = showing ? (int)(ci.ptScreenPos.x - mr.left) : -1;
            int cy = showing ? (int)(ci.ptScreenPos.y - mr.top) : -1;
            int moved = (!showing && g_cur_saved) ||
                (showing && (!g_cur_saved || cx != g_cur_x || cy != g_cur_y));
            if (moved) {
                cursor_restore(dst, g_dxgi_w, g_dxgi_h);
                cursor_draw(dst, g_dxgi_w, g_dxgi_h);
                g_bd_win_frame_gen++;
            }
            return (int32_t)need;
        }
        return -1; // Fall back to GDI for initial cold frame.
    }
    if (FAILED(hr) || !res) {
        if (hr == DXGI_ERROR_ACCESS_LOST) {
            dxgi_shutdown();
            g_dxgi_tried = 0; // Allow clean re-init after display mode / UAC transition.
            g_cur_saved = 0;
        }
        return -1;
    }

    // Query DXGI dirty rectangles so unchanged screen areas skip CPU swizzle completely!
    RECT dirty_rects[64];
    UINT dirty_count = 0;
    int use_dirty = 0;
    if (!need_full && g_dxgi_has_img && info.TotalMetadataBufferSize > 0 && info.AccumulatedFrames > 0) {
        UINT move_req = 0;
        DXGI_OUTDUPL_MOVE_RECT dummy_move[1];
        HRESULT mhr = IDXGIOutputDuplication_GetFrameMoveRects(g_dupl, sizeof(dummy_move), dummy_move, &move_req);
        if (SUCCEEDED(mhr) && move_req == 0) {
            UINT dreq = 0;
            HRESULT dhr = IDXGIOutputDuplication_GetFrameDirtyRects(g_dupl, sizeof(dirty_rects), dirty_rects, &dreq);
            if (SUCCEEDED(dhr) && dreq > 0 && (dreq / sizeof(RECT)) <= 64u) {
                dirty_count = dreq / (UINT)sizeof(RECT);
                use_dirty = 1;
            }
        }
    }

    ID3D11Texture2D *tex = NULL;
    hr = IDXGIResource_QueryInterface(res, &IID_ID3D11Texture2D, (void **)&tex);
    IDXGIResource_Release(res);
    if (FAILED(hr) || !tex) {
        IDXGIOutputDuplication_ReleaseFrame(g_dupl);
        return -1;
    }

    ID3D11DeviceContext_CopyResource(g_d3d_ctx, (ID3D11Resource *)g_staging, (ID3D11Resource *)tex);
    ID3D11Texture2D_Release(tex);
    IDXGIOutputDuplication_ReleaseFrame(g_dupl);

    D3D11_MAPPED_SUBRESOURCE mapped;
    hr = ID3D11DeviceContext_Map(g_d3d_ctx, (ID3D11Resource *)g_staging, 0, D3D11_MAP_READ, 0, &mapped);
    if (FAILED(hr) || !mapped.pData) return -1;

    if (need_full) g_cur_saved = 0;
    else cursor_restore(dst, g_dxgi_w, g_dxgi_h);

    const uint8_t *src_base = (const uint8_t *)mapped.pData;
    size_t dst_stride = (size_t)g_dxgi_w * 4u;
    if (use_dirty) {
        for (UINT i = 0; i < dirty_count; i++) {
            int l = dirty_rects[i].left   < 0 ? 0 : (int)dirty_rects[i].left;
            int t = dirty_rects[i].top    < 0 ? 0 : (int)dirty_rects[i].top;
            int r = dirty_rects[i].right  > g_dxgi_w ? g_dxgi_w : (int)dirty_rects[i].right;
            int b = dirty_rects[i].bottom > g_dxgi_h ? g_dxgi_h : (int)dirty_rects[i].bottom;
            // Align horizontal span to 2 pixels for 64-bit SWAR row swizzle.
            l &= ~1;
            int rw = r - l;
            if (rw <= 0 || b <= t) continue;
            for (int y = t; y < b; y++) {
                swizzle_bgra_to_rgba_row(
                    src_base + (size_t)y * mapped.RowPitch + (size_t)l * 4u,
                    dst + (size_t)y * dst_stride + (size_t)l * 4u,
                    rw);
            }
        }
    } else {
        for (int y = 0; y < g_dxgi_h; y++) {
            swizzle_bgra_to_rgba_row(src_base + (size_t)y * mapped.RowPitch, dst + (size_t)y * dst_stride, g_dxgi_w);
        }
    }
    ID3D11DeviceContext_Unmap(g_d3d_ctx, (ID3D11Resource *)g_staging, 0);
    cursor_draw(dst, g_dxgi_w, g_dxgi_h);
    g_dxgi_has_img = 1;
    g_dxgi_rgba_dst = dst;
    g_dxgi_rgba_valid = 1;
    g_bd_win_frame_gen++;
    return (int32_t)need;
}

// Fast 1-pass DXGI read for H.264: maps GPU staging BGRA directly into caller's NV12 converter
// without any intermediate 20 MB RGBA swizzle buffer!
// Returns: 1 = frame supplied to cb, 0 = desktop & cursor completely unchanged (idle skip!), <0 = DXGI unavailable.
int32_t bd_win_dxgi_read_bgra(
    int32_t (*cb)(const uint8_t *bgra, uint32_t pitch, uint32_t w, uint32_t h,
                  int32_t cur_x, int32_t cur_y, int32_t cur_vis, void *ud),
    void *ud,
    int32_t force_read
) {
    ensure_dpi_and_timer();
    if (!cb || !dxgi_try_init()) return -1;

    CURSORINFO ci;
    ci.cbSize = sizeof(ci);
    int cur_vis = GetCursorInfo(&ci) && (ci.flags & CURSOR_SHOWING);
    RECT mr;
    active_mon_rect(&mr);
    int cur_x = cur_vis ? (int)(ci.ptScreenPos.x - mr.left) : -1;
    int cur_y = cur_vis ? (int)(ci.ptScreenPos.y - mr.top) : -1;
    static int s_last_cx = -9999, s_last_cy = -9999, s_last_cv = -1;
    int cur_moved = (cur_vis != s_last_cv) || (cur_vis && (cur_x != s_last_cx || cur_y != s_last_cy));

    DXGI_OUTDUPL_FRAME_INFO info;
    IDXGIResource *res = NULL;
    UINT timeout_ms = g_dxgi_has_img ? 0u : 16u;
    HRESULT hr = IDXGIOutputDuplication_AcquireNextFrame(g_dupl, timeout_ms, &info, &res);

    if (hr == DXGI_ERROR_WAIT_TIMEOUT) {
        if (!g_dxgi_has_img) return -1;
        if (!force_read && !cur_moved) return 0; // Instant 0.01 ms idle skip!
        // Reuse already-populated GPU staging texture without CopyResource!
        D3D11_MAPPED_SUBRESOURCE mapped;
        hr = ID3D11DeviceContext_Map(g_d3d_ctx, (ID3D11Resource *)g_staging, 0, D3D11_MAP_READ, 0, &mapped);
        if (FAILED(hr) || !mapped.pData) return -1;
        int32_t rc = cb((const uint8_t *)mapped.pData, mapped.RowPitch, (uint32_t)g_dxgi_w, (uint32_t)g_dxgi_h, cur_x, cur_y, cur_vis, ud);
        ID3D11DeviceContext_Unmap(g_d3d_ctx, (ID3D11Resource *)g_staging, 0);
        s_last_cx = cur_x; s_last_cy = cur_y; s_last_cv = cur_vis;
        if (cur_moved) g_bd_win_frame_gen++;
        return rc >= 0 ? 1 : rc;
    }

    if (FAILED(hr) || !res) {
        if (hr == DXGI_ERROR_ACCESS_LOST) {
            dxgi_shutdown();
            g_dxgi_tried = 0;
            g_cur_saved = 0;
        }
        return -1;
    }

    // Pointer-only DWM update (LastPresentTime == 0): desktop pixels did NOT change — skip 19.8 MB GPU->CPU CopyResource!
    if (g_dxgi_has_img && info.LastPresentTime.QuadPart == 0) {
        IDXGIResource_Release(res);
        IDXGIOutputDuplication_ReleaseFrame(g_dupl);
        if (!force_read && !cur_moved) return 0;
        D3D11_MAPPED_SUBRESOURCE mapped;
        hr = ID3D11DeviceContext_Map(g_d3d_ctx, (ID3D11Resource *)g_staging, 0, D3D11_MAP_READ, 0, &mapped);
        if (FAILED(hr) || !mapped.pData) return -1;
        int32_t rc = cb((const uint8_t *)mapped.pData, mapped.RowPitch, (uint32_t)g_dxgi_w, (uint32_t)g_dxgi_h, cur_x, cur_y, cur_vis, ud);
        ID3D11DeviceContext_Unmap(g_d3d_ctx, (ID3D11Resource *)g_staging, 0);
        s_last_cx = cur_x; s_last_cy = cur_y; s_last_cv = cur_vis;
        if (cur_moved) g_bd_win_frame_gen++;
        return rc >= 0 ? 1 : rc;
    }

    ID3D11Texture2D *tex = NULL;
    hr = IDXGIResource_QueryInterface(res, &IID_ID3D11Texture2D, (void **)&tex);
    IDXGIResource_Release(res);
    if (FAILED(hr) || !tex) {
        IDXGIOutputDuplication_ReleaseFrame(g_dupl);
        return -1;
    }

    ID3D11DeviceContext_CopyResource(g_d3d_ctx, (ID3D11Resource *)g_staging, (ID3D11Resource *)tex);
    ID3D11Texture2D_Release(tex);
    IDXGIOutputDuplication_ReleaseFrame(g_dupl);

    D3D11_MAPPED_SUBRESOURCE mapped;
    hr = ID3D11DeviceContext_Map(g_d3d_ctx, (ID3D11Resource *)g_staging, 0, D3D11_MAP_READ, 0, &mapped);
    if (FAILED(hr) || !mapped.pData) return -1;

    int32_t rc = cb((const uint8_t *)mapped.pData, mapped.RowPitch, (uint32_t)g_dxgi_w, (uint32_t)g_dxgi_h, cur_x, cur_y, cur_vis, ud);
    ID3D11DeviceContext_Unmap(g_d3d_ctx, (ID3D11Resource *)g_staging, 0);
    g_dxgi_has_img = 1;
    g_dxgi_rgba_valid = 0;
    s_last_cx = cur_x; s_last_cy = cur_y; s_last_cv = cur_vis;
    g_bd_win_frame_gen++;
    return rc >= 0 ? 1 : rc;
}

static void gdi_shutdown(void) {
    if (g_mem_dc) {
        if (g_old_bmp) { SelectObject(g_mem_dc, g_old_bmp); g_old_bmp = NULL; }
        DeleteDC(g_mem_dc);
        g_mem_dc = NULL;
    }
    if (g_dib) { DeleteObject(g_dib); g_dib = NULL; }
    g_bits = NULL;
    g_cached_w = 0;
    g_cached_h = 0;
}

static int ensure_dib(HDC screen_dc, int w, int h) {
    if (g_mem_dc && g_dib && g_bits && g_cached_w == w && g_cached_h == h) return 1;
    gdi_shutdown();

    g_mem_dc = CreateCompatibleDC(screen_dc);
    if (!g_mem_dc) return 0;

    BITMAPINFO bmi;
    memset(&bmi, 0, sizeof(bmi));
    bmi.bmiHeader.biSize        = sizeof(BITMAPINFOHEADER);
    bmi.bmiHeader.biWidth       = w;
    bmi.bmiHeader.biHeight      = -h;
    bmi.bmiHeader.biPlanes      = 1;
    bmi.bmiHeader.biBitCount    = 32;
    bmi.bmiHeader.biCompression = BI_RGB;

    g_dib = CreateDIBSection(screen_dc, &bmi, DIB_RGB_COLORS, &g_bits, NULL, 0);
    if (!g_dib || !g_bits) { DeleteDC(g_mem_dc); g_mem_dc = NULL; return 0; }
    g_old_bmp = SelectObject(g_mem_dc, g_dib);
    g_cached_w = w; g_cached_h = h;
    return 1;
}

int32_t bd_win_monitor_count(void) {
    ensure_dpi_and_timer();
    refresh_monitors();
    return (int32_t)g_mon_count;
}

int32_t bd_win_set_monitor(int32_t idx) {
    ensure_dpi_and_timer();
    refresh_monitors();
    if (idx < 0 || idx >= g_mon_count) idx = 0;
    if (idx != g_mon_idx) {
        g_mon_idx = idx;
        dxgi_shutdown();
        g_dxgi_tried = 0;
        g_cur_saved = 0;
        g_bd_win_frame_gen++;
    }
    return (int32_t)g_mon_idx;
}

int32_t bd_win_screen_size(uint32_t *out_w, uint32_t *out_h) {
    ensure_dpi_and_timer();
    RECT mr;
    active_mon_rect(&mr);
    int w = mr.right - mr.left;
    int h = mr.bottom - mr.top;
    if (w <= 0 || h <= 0) return -1;
    if (out_w) *out_w = (uint32_t)w;
    if (out_h) *out_h = (uint32_t)h;
    return 0;
}

static int g_is_system_cached = -1;
static ULONGLONG g_last_desk_sync_ms = 0;

static int is_running_as_system(void) {
    if (g_is_system_cached >= 0) return g_is_system_cached;
    int is_sys = 0;
    HANDLE tok = NULL;
    if (OpenProcessToken(GetCurrentProcess(), TOKEN_QUERY, &tok)) {
        uint8_t ubuf[128];
        DWORD len = 0;
        if (GetTokenInformation(tok, TokenUser, ubuf, sizeof(ubuf), &len)) {
            uint8_t sbuf[SECURITY_MAX_SID_SIZE];
            DWORD ssz = sizeof(sbuf);
            if (CreateWellKnownSid(WinLocalSystemSid, NULL, sbuf, &ssz)) {
                is_sys = EqualSid(((TOKEN_USER *)ubuf)->User.Sid, sbuf) ? 1 : 0;
            }
        }
        CloseHandle(tok);
    }
    g_is_system_cached = is_sys;
    return is_sys;
}

// Automatically attaches thread to active input desktop (Winlogon Lock Screen / UAC) ONLY when running as SYSTEM.
static void sync_input_desktop(void) {
    if (!is_running_as_system()) return;
    ULONGLONG now = GetTickCount64();
    if (now - g_last_desk_sync_ms < 250u) return;
    g_last_desk_sync_ms = now;
    HDESK hDesk = OpenInputDesktop(0, FALSE,
        DESKTOP_READOBJECTS | DESKTOP_WRITEOBJECTS | DESKTOP_CREATEWINDOW | DESKTOP_SWITCHDESKTOP | GENERIC_ALL);
    if (!hDesk) hDesk = OpenInputDesktop(0, FALSE, GENERIC_READ);
    if (hDesk) {
        HDESK cur = GetThreadDesktop(GetCurrentThreadId());
        wchar_t n1[64] = {0}, n2[64] = {0};
        DWORD l1 = 0, l2 = 0;
        GetUserObjectInformationW(hDesk, UOI_NAME, n1, sizeof(n1), &l1);
        if (cur) GetUserObjectInformationW(cur, UOI_NAME, n2, sizeof(n2), &l2);
        if (wcscmp(n1, n2) != 0) {
            if (SetThreadDesktop(hDesk)) {
                dxgi_shutdown();
                g_dxgi_tried = 0;
                gdi_shutdown();
                g_cur_saved = 0;
            }
        }
        CloseDesktop(hDesk);
    }
}

int32_t bd_win_capture_rgba(uint8_t *dst, size_t dst_cap, uint32_t *out_w, uint32_t *out_h) {
    ensure_dpi_and_timer();
    sync_input_desktop();

    // Fast path: DXGI Desktop Duplication GPU capture (1-4 ms on 3440x1440, ~0 ms when unchanged).
    int32_t dxgi_rc = dxgi_capture_rgba(dst, dst_cap, out_w, out_h);
    if (dxgi_rc > 0) return dxgi_rc;

    // Fallback: persistent zero-OS-alloc GDI DIB capture + 64-bit SWAR swizzle (supports multi-monitor offsets!).
    RECT mr;
    active_mon_rect(&mr);
    int w = mr.right - mr.left;
    int h = mr.bottom - mr.top;
    if (w <= 0 || h <= 0) return -1;
    size_t need = (size_t)w * (size_t)h * 4u;
    if (out_w) *out_w = (uint32_t)w;
    if (out_h) *out_h = (uint32_t)h;
    if (!dst || dst_cap < need) return -2;

    HDC screen_dc = GetDC(NULL);
    if (!screen_dc) return -3;
    if (!ensure_dib(screen_dc, w, h)) { ReleaseDC(NULL, screen_dc); return -4; }

    BOOL ok = BitBlt(g_mem_dc, 0, 0, w, h, screen_dc, mr.left, mr.top, SRCCOPY | CAPTUREBLT);
    ReleaseDC(NULL, screen_dc);
    if (!ok) return -5;
    g_dxgi_rgba_valid = 0;

    const uint8_t *src = (const uint8_t *)g_bits;
    size_t stride = (size_t)w * 4u;
    g_cur_saved = 0;
    for (int y = 0; y < h; y++) {
        swizzle_bgra_to_rgba_row(src + (size_t)y * stride, dst + (size_t)y * stride, w);
    }
    cursor_draw(dst, w, h);
    g_bd_win_frame_gen++;
    return (int32_t)need;
}

int32_t bd_win_mouse_move(uint16_t x, uint16_t y, uint16_t w, uint16_t h) {
    ensure_dpi_and_timer();
    sync_input_desktop();
    if (w == 0 || h == 0) return -1;
    RECT mr;
    active_mon_rect(&mr);
    int mw = mr.right - mr.left;
    int mh = mr.bottom - mr.top;
    int vx = GetSystemMetrics(SM_XVIRTUALSCREEN);
    int vy = GetSystemMetrics(SM_YVIRTUALSCREEN);
    int vw = GetSystemMetrics(SM_CXVIRTUALSCREEN);
    int vh = GetSystemMetrics(SM_CYVIRTUALSCREEN);
    if (vw <= 1) vw = GetSystemMetrics(SM_CXSCREEN);
    if (vh <= 1) vh = GetSystemMetrics(SM_CYSCREEN);
    double abs_px_x = (double)mr.left + ((double)x * (double)(mw > 1 ? mw - 1 : 1)) / (double)(w > 1 ? w - 1 : 1);
    double abs_px_y = (double)mr.top  + ((double)y * (double)(mh > 1 ? mh - 1 : 1)) / (double)(h > 1 ? h - 1 : 1);
    double nx = (abs_px_x - (double)vx) * 65535.0 / (double)(vw > 1 ? vw - 1 : 1);
    double ny = (abs_px_y - (double)vy) * 65535.0 / (double)(vh > 1 ? vh - 1 : 1);
    if (nx < 0.0) nx = 0.0; if (nx > 65535.0) nx = 65535.0;
    if (ny < 0.0) ny = 0.0; if (ny > 65535.0) ny = 65535.0;

    INPUT inp;
    memset(&inp, 0, sizeof(inp));
    inp.type = INPUT_MOUSE;
    inp.mi.dx = (LONG)(nx + 0.5);
    inp.mi.dy = (LONG)(ny + 0.5);
    inp.mi.dwFlags = MOUSEEVENTF_MOVE | MOUSEEVENTF_ABSOLUTE | MOUSEEVENTF_VIRTUALDESK;
    return SendInput(1, &inp, sizeof(INPUT)) == 1 ? 0 : -1;
}

int32_t bd_win_mouse_button(uint8_t button, uint8_t down) {
    INPUT inp;
    memset(&inp, 0, sizeof(inp));
    inp.type = INPUT_MOUSE;
    if (button == 0) {
        inp.mi.dwFlags = down ? MOUSEEVENTF_LEFTDOWN : MOUSEEVENTF_LEFTUP;
    } else if (button == 1) {
        inp.mi.dwFlags = down ? MOUSEEVENTF_RIGHTDOWN : MOUSEEVENTF_RIGHTUP;
    } else if (button == 2) {
        inp.mi.dwFlags = down ? MOUSEEVENTF_MIDDLEDOWN : MOUSEEVENTF_MIDDLEUP;
    } else {
        return -1;
    }
    return SendInput(1, &inp, sizeof(INPUT)) == 1 ? 0 : -1;
}

int32_t bd_win_mouse_wheel(int16_t delta_y) {
    INPUT inp;
    memset(&inp, 0, sizeof(inp));
    inp.type = INPUT_MOUSE;
    inp.mi.dwFlags = MOUSEEVENTF_WHEEL;
    inp.mi.mouseData = (DWORD)(int32_t)delta_y;
    return SendInput(1, &inp, sizeof(INPUT)) == 1 ? 0 : -1;
}

static int is_extended_vk(uint16_t vk) {
    return vk == VK_RCONTROL || vk == VK_RMENU || vk == VK_LWIN || vk == VK_RWIN ||
           vk == VK_INSERT || vk == VK_DELETE || vk == VK_HOME || vk == VK_END ||
           vk == VK_PRIOR || vk == VK_NEXT ||
           vk == VK_LEFT || vk == VK_RIGHT || vk == VK_UP || vk == VK_DOWN ||
           vk == VK_DIVIDE || vk == VK_NUMLOCK || vk == VK_SNAPSHOT || vk == VK_APPS;
}

int32_t bd_win_key_event(uint16_t vk, uint8_t down) {
    sync_input_desktop();
    INPUT inp;
    memset(&inp, 0, sizeof(inp));
    inp.type = INPUT_KEYBOARD;
    UINT sc = MapVirtualKeyW((UINT)vk, MAPVK_VK_TO_VSC);
    DWORD flags = down ? 0 : KEYEVENTF_KEYUP;
    if (is_extended_vk(vk)) flags |= KEYEVENTF_EXTENDEDKEY;
    // Use real hardware scancodes so DirectInput/RawInput games (e.g. WoW WASD) and desktop apps both work natively.
    if (sc != 0 && vk != VK_LWIN && vk != VK_RWIN) {
        inp.ki.wVk = 0;
        inp.ki.wScan = (WORD)(sc & 0xFFu);
        flags |= KEYEVENTF_SCANCODE;
    } else {
        inp.ki.wVk = (WORD)vk;
        inp.ki.wScan = (WORD)(sc & 0xFFu);
    }
    inp.ki.dwFlags = flags;
    return SendInput(1, &inp, sizeof(INPUT)) == 1 ? 0 : -1;
}

int32_t bd_win_key_unicode(uint16_t utf16, uint8_t down) {
    INPUT inp;
    memset(&inp, 0, sizeof(inp));
    inp.type = INPUT_KEYBOARD;
    inp.ki.wVk = 0;
    inp.ki.wScan = (WORD)utf16;
    inp.ki.dwFlags = KEYEVENTF_UNICODE | (down ? 0 : KEYEVENTF_KEYUP);
    return SendInput(1, &inp, sizeof(INPUT)) == 1 ? 0 : -1;
}

// Returns current clipboard sequence number (0 if clipboard is marked private by a password manager!).
uint32_t bd_win_clipboard_seq(void) {
    static UINT fmt_ignore = 0, fmt_excl = 0;
    if (!fmt_ignore) {
        fmt_ignore = RegisterClipboardFormatW(L"Clipboard Viewer Ignore");
        fmt_excl = RegisterClipboardFormatW(L"ExcludeClipboardContentFromMonitorProcessing");
    }
    if ((fmt_ignore && IsClipboardFormatAvailable(fmt_ignore)) ||
        (fmt_excl && IsClipboardFormatAvailable(fmt_excl))) {
        return 0u;
    }
    return (uint32_t)GetClipboardSequenceNumber();
}

int32_t bd_win_clipboard_get(uint8_t *dst, size_t dst_cap) {
    if (!dst || dst_cap == 0) return -1;
    if (bd_win_clipboard_seq() == 0u) return 0; // Never exfiltrate password-manager entries!
    if (!OpenClipboard(NULL)) return -2;
    HANDLE hdata = GetClipboardData(CF_UNICODETEXT);
    if (!hdata) { CloseClipboard(); return 0; }
    const wchar_t *wstr = (const wchar_t *)GlobalLock(hdata);
    if (!wstr) { CloseClipboard(); return -3; }
    int needed = WideCharToMultiByte(CP_UTF8, 0, wstr, -1, (char *)dst, (int)dst_cap, NULL, NULL);
    GlobalUnlock(hdata);
    CloseClipboard();
    if (needed <= 0) return -4;
    return needed - 1;
}

int32_t bd_win_clipboard_set(const uint8_t *src, size_t len) {
    if (!src) return -1;
    int wlen = MultiByteToWideChar(CP_UTF8, 0, (const char *)src, (int)len, NULL, 0);
    if (wlen < 0) return -2;
    HGLOBAL hmem = GlobalAlloc(GMEM_MOVEABLE, (size_t)(wlen + 1) * sizeof(wchar_t));
    if (!hmem) return -3;
    wchar_t *wbuf = (wchar_t *)GlobalLock(hmem);
    if (!wbuf) { GlobalFree(hmem); return -4; }
    MultiByteToWideChar(CP_UTF8, 0, (const char *)src, (int)len, wbuf, wlen);
    wbuf[wlen] = L'\0';
    GlobalUnlock(hmem);
    if (!OpenClipboard(NULL)) { GlobalFree(hmem); return -5; }
    EmptyClipboard();
    if (!SetClipboardData(CF_UNICODETEXT, hmem)) { CloseClipboard(); GlobalFree(hmem); return -6; }
    CloseClipboard();
    return 0;
}

static void bd_win_config_path_w(const wchar_t *name, wchar_t out[MAX_PATH]) {
    wchar_t lad[MAX_PATH] = {0};
    if (!GetEnvironmentVariableW(L"LOCALAPPDATA", lad, MAX_PATH)) wcscpy(lad, L".");
    wchar_t dir[MAX_PATH];
    _snwprintf(dir, MAX_PATH, L"%ls\\BloodDesk", lad);
    CreateDirectoryW(dir, NULL);
    _snwprintf(out, MAX_PATH, L"%ls\\%ls", dir, name);
}

int32_t bd_win_load_identity(uint8_t *out_seed, size_t cap) {
    if (!out_seed || cap < 32u) return 0;
    wchar_t path[MAX_PATH];
    bd_win_config_path_w(L"identity.bin", path);
    FILE *f = _wfopen(path, L"rb");
    if (!f) return 0;
    size_t n = fread(out_seed, 1, 32u, f);
    fclose(f);
    return n == 32u ? 32 : 0;
}

int32_t bd_win_save_identity(const uint8_t *seed, size_t len) {
    if (!seed || len < 32u) return -1;
    wchar_t path[MAX_PATH];
    bd_win_config_path_w(L"identity.bin", path);
    FILE *f = _wfopen(path, L"wb");
    if (!f) return -2;
    size_t n = fwrite(seed, 1, 32u, f);
    fclose(f);
    return n == 32u ? 0 : -3;
}

int32_t bd_win_load_password_hash(uint8_t *dst, size_t cap) {
    if (!dst || cap < 16u) return 0;
    wchar_t path[MAX_PATH];
    bd_win_config_path_w(L"config.ini", path);
    FILE *f = _wfopen(path, L"r");
    if (!f) return 0;
    char line[256];
    int32_t res = 0;
    while (fgets(line, sizeof(line), f)) {
        if (strncmp(line, "pass_hash=", 10) == 0) {
            char *val = line + 10;
            char *nl = strpbrk(val, "\r\n");
            if (nl) *nl = '\0';
            size_t len = strlen(val);
            if (len > 0 && len <= cap) {
                memcpy(dst, val, len);
                res = (int32_t)len;
            }
            break;
        }
    }
    fclose(f);
    return res;
}

static int sanitize_download_path(const uint8_t *name, size_t name_len, wchar_t *full_out, size_t full_cap) {
    if (!name || name_len == 0 || !full_out || full_cap < 64u) return 0;
    char clean[128];
    size_t clen = 0;
    for (size_t i = 0; i < name_len && clen < 110; i++) {
        uint8_t c = name[i];
        if ((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '.' || c == '_' || c == '-') {
            clean[clen++] = (char)c;
        } else if (c == ' ') {
            clean[clen++] = '_';
        }
    }
    size_t start = 0;
    while (start < clen && clean[start] == '.') start++;
    if (start >= clen) { memcpy(clean, "file.bin", 9); }
    else if (start > 0) { memmove(clean, clean + start, clen - start); clean[clen - start] = '\0'; }
    else { clean[clen] = '\0'; }

    wchar_t prof[MAX_PATH] = {0}, dl[MAX_PATH], dir[MAX_PATH], wname[128];
    if (!GetEnvironmentVariableW(L"USERPROFILE", prof, MAX_PATH)) wcscpy(prof, L".");
    _snwprintf(dl, MAX_PATH, L"%ls\\Downloads", prof);
    CreateDirectoryW(dl, NULL);
    _snwprintf(dir, MAX_PATH, L"%ls\\BloodDesk", dl);
    CreateDirectoryW(dir, NULL);
    MultiByteToWideChar(CP_UTF8, 0, clean, -1, wname, 128);
    _snwprintf(full_out, full_cap, L"%ls\\%ls", dir, wname);
    return 1;
}

static FILE    *g_wr_f = NULL;
static wchar_t  g_wr_path[MAX_PATH + 16] = {0};
static wchar_t  g_wr_tmp[MAX_PATH + 16] = {0};
static uint64_t g_wr_pos = 0;

static int win_is_disk_full(int err_no, DWORD win_err) {
    return err_no == ENOSPC || win_err == ERROR_DISK_FULL || win_err == ERROR_HANDLE_DISK_FULL;
}

static void win_wr_abort(void) {
    if (g_wr_f) {
        fclose(g_wr_f);
        g_wr_f = NULL;
    }
    if (g_wr_tmp[0] != L'\0') {
        DeleteFileW(g_wr_tmp);
        g_wr_tmp[0] = L'\0';
    }
    g_wr_path[0] = L'\0';
    g_wr_pos = 0;
}

// Writes a sanitized file transfer chunk atomically to `<name>.part` inside %USERPROFILE%\Downloads\BloodDesk\ (4 GiB cap).
// Sentinel offsets: UINT64_MAX-1 = flush+commit atomic rename, UINT64_MAX-2 = abort+delete partial, UINT64_MAX = close+cleanup.
// Returns bytes written (>=0), -57 on disk full (ENOSPC), or negative error code on I/O failure.
int32_t bd_win_file_write_chunk(
    const uint8_t *name, size_t name_len,
    uint64_t offset,
    const uint8_t *data, size_t data_len
) {
    if (offset == UINT64_MAX || offset == (UINT64_MAX - 2ull)) {
        win_wr_abort();
        return 0;
    }
    if (offset == (UINT64_MAX - 1ull)) {
        if (!g_wr_f || g_wr_tmp[0] == L'\0' || g_wr_path[0] == L'\0') return -5;
        errno = 0;
        SetLastError(0);
        int fl = fflush(g_wr_f);
        int fl_err = errno;
        DWORD fl_werr = GetLastError();
        errno = 0;
        SetLastError(0);
        int cl = fclose(g_wr_f);
        int cl_err = errno;
        DWORD cl_werr = GetLastError();
        g_wr_f = NULL;
        if (fl != 0 || cl != 0) {
            DeleteFileW(g_wr_tmp);
            g_wr_tmp[0] = L'\0';
            g_wr_path[0] = L'\0';
            g_wr_pos = 0;
            return (win_is_disk_full(fl_err, fl_werr) || win_is_disk_full(cl_err, cl_werr)) ? -57 : -5;
        }
        BOOL mv = MoveFileExW(g_wr_tmp, g_wr_path, MOVEFILE_REPLACE_EXISTING);
        DWORD mv_werr = mv ? 0 : GetLastError();
        if (!mv) DeleteFileW(g_wr_tmp);
        g_wr_tmp[0] = L'\0';
        g_wr_path[0] = L'\0';
        g_wr_pos = 0;
        if (!mv) return win_is_disk_full(0, mv_werr) ? -57 : -5;
        return 0;
    }
    const uint64_t max_file = 4ull * 1024ull * 1024ull * 1024ull;
    if (!name || name_len == 0 || offset > max_file || (uint64_t)data_len > max_file - offset) return -1;
    wchar_t full[MAX_PATH];
    if (!sanitize_download_path(name, name_len, full, MAX_PATH)) return -1;

    if (!g_wr_f || offset == 0 || wcscmp(full, g_wr_path) != 0) {
        win_wr_abort();
        _snwprintf(g_wr_tmp, MAX_PATH + 16, L"%ls.part", full);
        errno = 0;
        SetLastError(0);
        g_wr_f = _wfopen(g_wr_tmp, offset == 0 ? L"wb" : L"r+b");
        if (!g_wr_f && offset > 0) g_wr_f = _wfopen(g_wr_tmp, L"wb");
        if (!g_wr_f) {
            int e = errno; DWORD we = GetLastError();
            g_wr_tmp[0] = L'\0';
            g_wr_path[0] = L'\0';
            return win_is_disk_full(e, we) ? -57 : -2;
        }
        setvbuf(g_wr_f, NULL, _IOFBF, 1024 * 1024);
        wcscpy(g_wr_path, full);
        g_wr_pos = 0;
    }
    if (offset != g_wr_pos) {
        if (_fseeki64(g_wr_f, (long long)offset, SEEK_SET) != 0) { win_wr_abort(); return -3; }
        g_wr_pos = offset;
    }
    errno = 0;
    SetLastError(0);
    size_t wr = (data && data_len > 0) ? fwrite(data, 1, data_len, g_wr_f) : 0;
    g_wr_pos += wr;
    if (wr != data_len) {
        int e = errno; DWORD we = GetLastError();
        return win_is_disk_full(e, we) ? -57 : -4;
    }
    return (int32_t)wr;
}

// Returns sanitized file size in %USERPROFILE%\Downloads\BloodDesk\ (or -1 if missing) for BloodHTTP downloads.
int64_t bd_win_file_size(const uint8_t *name, size_t name_len) {
    if (g_wr_f) { fclose(g_wr_f); g_wr_f = NULL; g_wr_path[0] = L'\0'; g_wr_pos = 0; }
    wchar_t full[MAX_PATH];
    if (!sanitize_download_path(name, name_len, full, MAX_PATH)) return -1;
    WIN32_FILE_ATTRIBUTE_DATA fad;
    if (!GetFileAttributesExW(full, GetFileExInfoStandard, &fad)) return -1;
    if ((fad.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0) return -1;
    return (int64_t)(((uint64_t)fad.nFileSizeHigh << 32) | (uint64_t)fad.nFileSizeLow);
}

// Lists regular non-.part files in %USERPROFILE%\Downloads\BloodDesk\ as "name|size\n" lines.
int32_t bd_win_file_list(uint8_t *dst, size_t cap) {
    if (!dst || cap < 2u) return 0;
    wchar_t home[MAX_PATH], pat[MAX_PATH];
    DWORD n = GetEnvironmentVariableW(L"USERPROFILE", home, MAX_PATH);
    if (n == 0 || n >= MAX_PATH - 48) return 0;
    _snwprintf(pat, MAX_PATH, L"%ls\\Downloads\\BloodDesk\\*", home);
    WIN32_FIND_DATAW fd;
    HANDLE h = FindFirstFileW(pat, &fd);
    if (h == INVALID_HANDLE_VALUE) return 0;
    size_t pos = 0;
    do {
        if ((fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0) continue;
        if (fd.cFileName[0] == L'.') continue;
        char utf8[260];
        int ulen = WideCharToMultiByte(CP_UTF8, 0, fd.cFileName, -1, utf8, (int)sizeof(utf8), NULL, NULL);
        if (ulen <= 1) continue;
        size_t nlen = (size_t)(ulen - 1);
        if (nlen >= 5 && strcmp(utf8 + nlen - 5, ".part") == 0) continue;
        if (strchr(utf8, '|') || strchr(utf8, '\n') || strchr(utf8, '\r')) continue;
        uint64_t fsz = ((uint64_t)fd.nFileSizeHigh << 32) | (uint64_t)fd.nFileSizeLow;
        int wrote = snprintf((char *)dst + pos, cap - pos, "%s|%llu\n", utf8, (unsigned long long)fsz);
        if (wrote <= 0 || pos + (size_t)wrote >= cap) break;
        pos += (size_t)wrote;
    } while (FindNextFileW(h, &fd));
    FindClose(h);
    return (int32_t)pos;
}

static FILE    *g_rd_f = NULL;
static wchar_t  g_rd_path[MAX_PATH] = {0};
static uint64_t g_rd_pos = 0;

// Reads a streaming file chunk from %USERPROFILE%\Downloads\BloodDesk\ for BloodHTTP downloads (cached handle).
int32_t bd_win_file_read_chunk(
    const uint8_t *name, size_t name_len,
    uint64_t offset,
    uint8_t *out_buf, size_t out_cap
) {
    if (offset == UINT64_MAX) {
        if (g_rd_f) { fclose(g_rd_f); g_rd_f = NULL; g_rd_path[0] = L'\0'; g_rd_pos = 0; }
        return 0;
    }
    if (!out_buf || out_cap == 0) return -1;
    wchar_t full[MAX_PATH];
    if (!sanitize_download_path(name, name_len, full, MAX_PATH)) return -1;
    if (!g_rd_f || wcscmp(full, g_rd_path) != 0) {
        if (g_rd_f) { fclose(g_rd_f); g_rd_f = NULL; }
        g_rd_f = _wfopen(full, L"rb");
        if (!g_rd_f) { g_rd_path[0] = L'\0'; return -2; }
        setvbuf(g_rd_f, NULL, _IOFBF, 1024 * 1024);
        wcscpy(g_rd_path, full);
        g_rd_pos = 0;
    }
    if (offset != g_rd_pos) {
        if (_fseeki64(g_rd_f, (long long)offset, SEEK_SET) != 0) { fclose(g_rd_f); g_rd_f = NULL; return -3; }
        g_rd_pos = offset;
    }
    size_t rd = fread(out_buf, 1, out_cap, g_rd_f);
    g_rd_pos += rd;
    if (rd < out_cap) { fclose(g_rd_f); g_rd_f = NULL; g_rd_path[0] = L'\0'; g_rd_pos = 0; }
    return (int32_t)rd;
}

// Releases idle DXGI/GDI capture textures and asks Windows to trim the working set down to bare minimum RSS.
void bd_win_trim_memory(void) {
    dxgi_shutdown();
    g_dxgi_tried = 0;
    g_cur_saved = 0;
    gdi_shutdown();
    SetProcessWorkingSetSize(GetCurrentProcess(), (SIZE_T)-1, (SIZE_T)-1);
}

// ---- Non-blocking IPv4 UDP video transport (0 Head-of-Line blocking for RS-FEC WAN streaming) ----
static SOCKET g_udp_sock = INVALID_SOCKET;
static int    g_wsa_udp  = 0;

void bd_udp_close(void) {
    if (g_udp_sock != INVALID_SOCKET) {
        closesocket(g_udp_sock);
        g_udp_sock = INVALID_SOCKET;
    }
}

int32_t bd_udp_open(uint16_t port) {
    if (!g_wsa_udp) {
        WSADATA wsa;
        if (WSAStartup(MAKEWORD(2, 2), &wsa) != 0) return -1;
        g_wsa_udp = 1;
    }
    bd_udp_close();
    SOCKET s = socket(AF_INET, SOCK_DGRAM, IPPROTO_UDP);
    if (s == INVALID_SOCKET) return -2;

    u_long nb = 1;
    ioctlsocket(s, FIONBIO, &nb);
    int buf_sz = 2 * 1024 * 1024;
    setsockopt(s, SOL_SOCKET, SO_SNDBUF, (const char *)&buf_sz, sizeof(buf_sz));
    setsockopt(s, SOL_SOCKET, SO_RCVBUF, (const char *)&buf_sz, sizeof(buf_sz));

    struct sockaddr_in sa;
    memset(&sa, 0, sizeof(sa));
    sa.sin_family = AF_INET;
    sa.sin_addr.s_addr = htonl(INADDR_ANY);
    sa.sin_port = htons(port);
    if (bind(s, (struct sockaddr *)&sa, sizeof(sa)) != 0) {
        if (port != 0) {
            sa.sin_port = 0;
            if (bind(s, (struct sockaddr *)&sa, sizeof(sa)) != 0) {
                closesocket(s);
                return -3;
            }
        } else {
            closesocket(s);
            return -3;
        }
    }
    int slen = sizeof(sa);
    if (getsockname(s, (struct sockaddr *)&sa, &slen) != 0) {
        closesocket(s);
        return -4;
    }
    g_udp_sock = s;
    return (int32_t)ntohs(sa.sin_port);
}

int32_t bd_udp_send(uint32_t dst_ip_be, uint16_t dst_port, const uint8_t *data, size_t len) {
    if (g_udp_sock == INVALID_SOCKET || !data || len == 0) return -1;
    struct sockaddr_in sa;
    memset(&sa, 0, sizeof(sa));
    sa.sin_family = AF_INET;
    sa.sin_addr.s_addr = dst_ip_be;
    sa.sin_port = htons(dst_port);
    int rc = sendto(g_udp_sock, (const char *)data, (int)len, 0, (const struct sockaddr *)&sa, sizeof(sa));
    return rc >= 0 ? (int32_t)rc : -1;
}

int32_t bd_udp_recv(uint8_t *dst, size_t cap, uint32_t *out_ip_be, uint16_t *out_port) {
    if (g_udp_sock == INVALID_SOCKET || !dst || cap == 0) return -1;
    struct sockaddr_in from;
    int flen = sizeof(from);
    int rc = recvfrom(g_udp_sock, (char *)dst, (int)cap, 0, (struct sockaddr *)&from, &flen);
    if (rc < 0) {
        int err = WSAGetLastError();
        if (err == WSAEWOULDBLOCK || err == WSAECONNRESET || err == WSAEINTR) return 0;
        return -1;
    }
    if (out_ip_be) *out_ip_be = from.sin_addr.s_addr;
    if (out_port)  *out_port  = ntohs(from.sin_port);
    return (int32_t)rc;
}

// ---- Ephemeral NIST P-256 ECDSA keypair + DER signing for BloodRTC DTLS 1.2 (Windows CNG, 0 deps) ----
static BCRYPT_ALG_HANDLE g_p256_alg = NULL;
static BCRYPT_KEY_HANDLE g_p256_key = NULL;
static uint8_t           g_p256_pub[65];
static int               g_p256_ready = 0;

int32_t bd_p256_init(uint8_t *out_pub65, size_t cap) {
    if (!out_pub65 || cap < 65u) return -1;
    if (g_p256_ready) {
        memcpy(out_pub65, g_p256_pub, 65u);
        return 65;
    }
    if (!g_p256_alg) {
        if (BCryptOpenAlgorithmProvider(&g_p256_alg, BCRYPT_ECDSA_P256_ALGORITHM, NULL, 0) != 0) return -2;
    }
    if (g_p256_key) { BCryptDestroyKey(g_p256_key); g_p256_key = NULL; }
    if (BCryptGenerateKeyPair(g_p256_alg, &g_p256_key, 256, 0) != 0) return -3;
    if (BCryptFinalizeKeyPair(g_p256_key, 0) != 0) {
        BCryptDestroyKey(g_p256_key); g_p256_key = NULL;
        return -4;
    }
    uint8_t blob[128];
    ULONG cb = 0;
    if (BCryptExportKey(g_p256_key, NULL, BCRYPT_ECCPUBLIC_BLOB, blob, sizeof(blob), &cb, 0) != 0 || cb < 72u) {
        return -5;
    }
    g_p256_pub[0] = 0x04u;
    memcpy(g_p256_pub + 1, blob + 8, 64u);
    g_p256_ready = 1;
    memcpy(out_pub65, g_p256_pub, 65u);
    return 65;
}

static size_t der_encode_uint32b(const uint8_t in[32], uint8_t *out) {
    size_t s = 0;
    while (s < 31u && in[s] == 0u) s++;
    int pad = (in[s] & 0x80u) != 0u ? 1 : 0;
    size_t len = (32u - s) + (size_t)pad;
    out[0] = 0x02u;
    out[1] = (uint8_t)len;
    size_t p = 2u;
    if (pad) out[p++] = 0x00u;
    memcpy(out + p, in + s, 32u - s);
    return p + (32u - s);
}

int32_t bd_p256_sign(const uint8_t *hash32, size_t hash_len, uint8_t *der_out, size_t cap) {
    if (!g_p256_ready || !g_p256_key || !hash32 || hash_len != 32u || !der_out || cap < 80u) return -1;
    uint8_t raw[64];
    ULONG cb = 0;
    if (BCryptSignHash(g_p256_key, NULL, (PUCHAR)hash32, 32u, raw, sizeof(raw), &cb, 0) != 0 || cb != 64u) {
        return -2;
    }
    uint8_t body[80];
    size_t rlen = der_encode_uint32b(raw, body);
    size_t slen = der_encode_uint32b(raw + 32, body + rlen);
    size_t total = rlen + slen;
    if (2u + total > cap) return -3;
    der_out[0] = 0x30u;
    der_out[1] = (uint8_t)total;
    memcpy(der_out + 2, body, total);
    return (int32_t)(2u + total);
}

// ---- Display enumeration, live resolution switching, and signed Virtual Display Driver (MttVDD) control ----
int32_t bd_display_list(uint8_t *dst, size_t cap) {
    if (!dst || cap < 64u) return -1;
    size_t pos = 0;
    DISPLAY_DEVICEW dd;
    memset(&dd, 0, sizeof(dd));
    dd.cb = sizeof(dd);
    int idx = 0;
    for (DWORD i = 0; EnumDisplayDevicesW(NULL, i, &dd, 0); i++) {
        if ((dd.StateFlags & DISPLAY_DEVICE_ATTACHED_TO_DESKTOP) != 0) {
            DEVMODEW dm;
            memset(&dm, 0, sizeof(dm));
            dm.dmSize = sizeof(dm);
            if (EnumDisplaySettingsW(dd.DeviceName, ENUM_CURRENT_SETTINGS, &dm)) {
                char dev[64] = {0}, gpu[128] = {0};
                WideCharToMultiByte(CP_UTF8, 0, dd.DeviceName, -1, dev, sizeof(dev) - 1, NULL, NULL);
                WideCharToMultiByte(CP_UTF8, 0, dd.DeviceString, -1, gpu, sizeof(gpu) - 1, NULL, NULL);
                int is_prim = (dd.StateFlags & DISPLAY_DEVICE_PRIMARY_DEVICE) != 0 ? 1 : 0;
                int is_virt = (strstr(gpu, "Virtual") != NULL || strstr(gpu, "VDD") != NULL || strstr(gpu, "Indirect") != NULL || strstr(gpu, "Parsec") != NULL) ? 1 : 0;
                int n = snprintf((char *)dst + pos, cap - pos,
                    "%d|%s|%lu|%lu|%lu|%d|%d|%s\n",
                    idx, dev,
                    (unsigned long)dm.dmPelsWidth,
                    (unsigned long)dm.dmPelsHeight,
                    (unsigned long)dm.dmDisplayFrequency,
                    is_prim, is_virt, gpu);
                if (n > 0 && pos + (size_t)n < cap) pos += (size_t)n;
                idx++;
            }
        }
        memset(&dd, 0, sizeof(dd));
        dd.cb = sizeof(dd);
    }
    return (int32_t)pos;
}

int32_t bd_display_set_mode(int32_t mon_idx, uint32_t width, uint32_t height, uint32_t hz) {
    if (mon_idx < 0 || width < 640u || height < 480u) return -1;
    DISPLAY_DEVICEW dd;
    memset(&dd, 0, sizeof(dd));
    dd.cb = sizeof(dd);
    int cur = 0;
    for (DWORD i = 0; EnumDisplayDevicesW(NULL, i, &dd, 0); i++) {
        if ((dd.StateFlags & DISPLAY_DEVICE_ATTACHED_TO_DESKTOP) != 0) {
            if (cur == mon_idx) {
                DEVMODEW dm;
                memset(&dm, 0, sizeof(dm));
                dm.dmSize = sizeof(dm);
                if (!EnumDisplaySettingsW(dd.DeviceName, ENUM_CURRENT_SETTINGS, &dm)) return -2;
                dm.dmPelsWidth = width;
                dm.dmPelsHeight = height;
                dm.dmFields = DM_PELSWIDTH | DM_PELSHEIGHT;
                if (hz >= 30u && hz <= 240u) {
                    dm.dmDisplayFrequency = hz;
                    dm.dmFields |= DM_DISPLAYFREQUENCY;
                }
                LONG rc = ChangeDisplaySettingsExW(dd.DeviceName, &dm, NULL, CDS_UPDATEREGISTRY, NULL);
                return rc == DISP_CHANGE_SUCCESSFUL ? 0 : (int32_t)rc;
            }
            cur++;
        }
        memset(&dd, 0, sizeof(dd));
        dd.cb = sizeof(dd);
    }
    return -3;
}

static int run_cmd_capture(const char *cmd, char *out, size_t cap) {
    FILE *p = _popen(cmd, "r");
    if (!p) return -1;
    size_t n = 0;
    if (out && cap > 1u) {
        n = fread(out, 1, cap - 1u, p);
        out[n] = '\0';
    }
    return _pclose(p);
}

// action: 0 = status (returns 1 if installed & active, 2 if installed & disabled, 0 if not installed),
//         1 = enable/add MttVDD virtual display at width x height @ hz,
//         2 = disable/remove MttVDD virtual display.
int32_t bd_display_vdd_manage(int32_t action, uint32_t width, uint32_t height, uint32_t hz) {
    char buf[4096];
    memset(buf, 0, sizeof(buf));
    run_cmd_capture("pnputil /enum-devices /class Display 2>nul", buf, sizeof(buf));
    const char *hit = strstr(buf, "MttVDD");
    if (!hit) hit = strstr(buf, "Virtual Display Driver");
    if (!hit) hit = strstr(buf, "ROOT\\MTTVDD");
    if (!hit) hit = strstr(buf, "Root\\MttVDD");
    if (!hit) {
        return 0; // No signed Virtual Display Driver (MttVDD) installed yet
    }
    // Walk back to Instance ID line ("Instance ID:" or "Id. de instancia:")
    const char *inst = NULL;
    const char *p = hit;
    while (p > buf && (hit - p) < 400) {
        if (strncmp(p, "ROOT\\", 5) == 0 || strncmp(p, "Root\\", 5) == 0) {
            inst = p;
            break;
        }
        p--;
    }
    char inst_id[160] = "ROOT\\MTTVDD\\0000";
    if (inst) {
        size_t k = 0;
        while (inst[k] && inst[k] != '\r' && inst[k] != '\n' && k + 1 < sizeof(inst_id)) {
            inst_id[k] = inst[k];
            k++;
        }
        inst_id[k] = '\0';
    }
    if (action == 0) {
        // Check if disabled/stopped near the matched entry
        const char *seg_end = hit + 300;
        if (seg_end > buf + sizeof(buf) - 1) seg_end = buf + sizeof(buf) - 1;
        char seg[320];
        size_t slen = (size_t)(seg_end - hit);
        if (slen >= sizeof(seg)) slen = sizeof(seg) - 1;
        memcpy(seg, hit, slen);
        seg[slen] = '\0';
        if (strstr(seg, "Disabled") || strstr(seg, "Deshabilitado") || strstr(seg, "Stopped")) return 2;
        return 1;
    }
    if (action == 1) {
        // Write requested custom resolution into MttVDD's C:\IddSampleDriver\option.txt if directory exists
        if (width >= 640u && height >= 480u) {
            if (hz < 30u || hz > 240u) hz = 60u;
            FILE *f = fopen("C:\\IddSampleDriver\\option.txt", "w");
            if (f) {
                fprintf(f, "1\n%u, %u, %u\n", width, height, hz);
                fclose(f);
            }
        }
        char cmd[320];
        snprintf(cmd, sizeof(cmd), "pnputil /enable-device \"%s\" >nul 2>&1", inst_id);
        int rc = system(cmd);
        return rc == 0 ? 1 : -2;
    }
    if (action == 2) {
        char cmd[320];
        snprintf(cmd, sizeof(cmd), "pnputil /disable-device \"%s\" >nul 2>&1", inst_id);
        int rc = system(cmd);
        return rc == 0 ? 1 : -2;
    }
    return -1;
}

// ---- Auto Screen-Match (snapshot original DEVMODEW, switch to best matching viewer mode, restore on disconnect) ----
static int      g_match_saved = 0;
static wchar_t  g_match_dev[64] = {0};
static DEVMODEW g_match_orig;

int32_t bd_display_match(int32_t action, int32_t mon_idx, uint32_t req_w, uint32_t req_h) {
    if (action == 0) {
        if (!g_match_saved) return 0;
        LONG rc = ChangeDisplaySettingsExW(g_match_dev, &g_match_orig, NULL, 0, NULL);
        g_match_saved = 0;
        refresh_monitors();
        dxgi_shutdown();
        g_dxgi_tried = 0;
        return rc == DISP_CHANGE_SUCCESSFUL ? 0 : (int32_t)rc;
    }
    if (req_w < 640u || req_h < 480u) return -1;
    DISPLAY_DEVICEW dd;
    memset(&dd, 0, sizeof(dd));
    dd.cb = sizeof(dd);
    int cur = 0;
    for (DWORD i = 0; EnumDisplayDevicesW(NULL, i, &dd, 0); i++) {
        if ((dd.StateFlags & DISPLAY_DEVICE_ATTACHED_TO_DESKTOP) != 0) {
            if (cur == mon_idx) {
                DEVMODEW orig;
                memset(&orig, 0, sizeof(orig));
                orig.dmSize = sizeof(orig);
                if (!EnumDisplaySettingsW(dd.DeviceName, ENUM_CURRENT_SETTINGS, &orig)) return -2;
                if (!g_match_saved) {
                    g_match_orig = orig;
                    wcsncpy(g_match_dev, dd.DeviceName, 63);
                    g_match_dev[63] = L'\0';
                    g_match_saved = 1;
                }
                DEVMODEW best = orig, cand;
                memset(&cand, 0, sizeof(cand));
                cand.dmSize = sizeof(cand);
                double req_ar = (double)req_w / (double)req_h;
                double best_score = 1e18;
                int found = 0;
                for (DWORD m = 0; EnumDisplaySettingsW(dd.DeviceName, m, &cand); m++) {
                    if (cand.dmPelsWidth < 800u || cand.dmPelsHeight < 600u || cand.dmBitsPerPel < 32u) continue;
                    double ar = (double)cand.dmPelsWidth / (double)cand.dmPelsHeight;
                    double ar_err = ar > req_ar ? (ar - req_ar) : (req_ar - ar);
                    double dw = (double)((int64_t)cand.dmPelsWidth - (int64_t)req_w);
                    double dh = (double)((int64_t)cand.dmPelsHeight - (int64_t)req_h);
                    double score = ar_err * 4000.0 + (dw < 0 ? -dw : dw) + (dh < 0 ? -dh : dh)
                        - (cand.dmDisplayFrequency >= 60u ? 40.0 : 0.0);
                    if (score < best_score) {
                        best_score = score;
                        best = cand;
                        found = 1;
                    }
                }
                if (!found) return -3;
                best.dmFields = DM_PELSWIDTH | DM_PELSHEIGHT | DM_DISPLAYFREQUENCY;
                LONG rc = ChangeDisplaySettingsExW(dd.DeviceName, &best, NULL, 0, NULL);
                if (rc == DISP_CHANGE_SUCCESSFUL) {
                    refresh_monitors();
                    dxgi_shutdown();
                    g_dxgi_tried = 0;
                    return 0;
                }
                return (int32_t)rc;
            }
            cur++;
        }
        memset(&dd, 0, sizeof(dd));
        dd.cb = sizeof(dd);
    }
    return -4;
}

// ---- Wake-on-LAN (102-byte AMD Magic Packet over SO_BROADCAST UDP) ----
int32_t bd_udp_wol(const uint8_t *mac6, uint32_t bcast_ip_be, uint16_t port) {
    if (!mac6) return -1;
    WSADATA wd;
    WSAStartup(MAKEWORD(2, 2), &wd);
    SOCKET s = socket(AF_INET, SOCK_DGRAM, IPPROTO_UDP);
    if (s == INVALID_SOCKET) return -2;
    BOOL bcast = TRUE;
    setsockopt(s, SOL_SOCKET, SO_BROADCAST, (const char *)&bcast, sizeof(bcast));
    uint8_t magic[102];
    memset(magic, 0xFF, 6);
    for (int i = 0; i < 16; i++) memcpy(magic + 6 + i * 6, mac6, 6);
    struct sockaddr_in dst;
    memset(&dst, 0, sizeof(dst));
    dst.sin_family = AF_INET;
    dst.sin_addr.s_addr = bcast_ip_be ? bcast_ip_be : htonl(INADDR_BROADCAST);
    dst.sin_port = htons(port ? port : 9u);
    int n = sendto(s, (const char *)magic, (int)sizeof(magic), 0, (struct sockaddr *)&dst, sizeof(dst));
    closesocket(s);
    return n == (int)sizeof(magic) ? 0 : -3;
}

// ---- Windows Secure Attention Sequence (real Ctrl+Alt+Del on Lock Screen / UAC via sas.dll) ----
typedef void (WINAPI *PFN_SendSAS)(BOOL AsUser);

int32_t bd_send_sas(void) {
    HMODULE mod = LoadLibraryW(L"sas.dll");
    if (!mod) return -1;
    PFN_SendSAS pSendSAS = (PFN_SendSAS)(void *)GetProcAddress(mod, "SendSAS");
    if (!pSendSAS) { FreeLibrary(mod); return -2; }
    pSendSAS(FALSE);
    FreeLibrary(mod);
    return 0;
}

// ---- Windows LocalSystem Service (Lock Screen / UAC / Task Manager unattended host supervisor) ----
#define BD_SVC_NAME L"BloodDeskService"
static SERVICE_STATUS        g_svc_status;
static SERVICE_STATUS_HANDLE g_svc_handle = NULL;
static HANDLE                g_svc_stop   = NULL;

static void WINAPI bd_svc_ctrl_handler(DWORD ctrl) {
    if (ctrl == SERVICE_CONTROL_STOP || ctrl == SERVICE_CONTROL_SHUTDOWN) {
        g_svc_status.dwCurrentState = SERVICE_STOP_PENDING;
        SetServiceStatus(g_svc_handle, &g_svc_status);
        if (g_svc_stop) SetEvent(g_svc_stop);
    }
}

static HANDLE spawn_system_console_host(DWORD sess_id) {
    HANDLE self_tok = NULL, dup_tok = NULL;
    if (!OpenProcessToken(GetCurrentProcess(), TOKEN_DUPLICATE | TOKEN_QUERY | TOKEN_ASSIGN_PRIMARY | TOKEN_ADJUST_SESSIONID, &self_tok)) {
        return NULL;
    }
    if (!DuplicateTokenEx(self_tok, MAXIMUM_ALLOWED, NULL, SecurityIdentification, TokenPrimary, &dup_tok)) {
        CloseHandle(self_tok);
        return NULL;
    }
    CloseHandle(self_tok);
    SetTokenInformation(dup_tok, TokenSessionId, &sess_id, sizeof(DWORD));

    wchar_t exe[MAX_PATH] = {0};
    GetModuleFileNameW(NULL, exe, MAX_PATH);
    wchar_t cmd[MAX_PATH + 128];
    _snwprintf(cmd, MAX_PATH + 128, L"\"%ls\" host --port 21118 --fps 60", exe);

    STARTUPINFOW si;
    PROCESS_INFORMATION pi;
    memset(&si, 0, sizeof(si));
    memset(&pi, 0, sizeof(pi));
    si.cb = sizeof(si);
    si.lpDesktop = L"winsta0\\default";
    BOOL ok = CreateProcessAsUserW(dup_tok, NULL, cmd, NULL, NULL, FALSE,
        CREATE_NO_WINDOW | NORMAL_PRIORITY_CLASS, NULL, NULL, &si, &pi);
    CloseHandle(dup_tok);
    if (!ok) return NULL;
    CloseHandle(pi.hThread);
    return pi.hProcess;
}

static void WINAPI bd_svc_main(DWORD argc, LPWSTR *argv) {
    (void)argc; (void)argv;
    g_svc_handle = RegisterServiceCtrlHandlerW(BD_SVC_NAME, bd_svc_ctrl_handler);
    if (!g_svc_handle) return;
    memset(&g_svc_status, 0, sizeof(g_svc_status));
    g_svc_status.dwServiceType = SERVICE_WIN32_OWN_PROCESS;
    g_svc_status.dwControlsAccepted = SERVICE_ACCEPT_STOP | SERVICE_ACCEPT_SHUTDOWN;
    g_svc_status.dwCurrentState = SERVICE_RUNNING;
    SetServiceStatus(g_svc_handle, &g_svc_status);

    g_svc_stop = CreateEventW(NULL, TRUE, FALSE, NULL);
    HANDLE child = NULL;
    DWORD cur_sess = 0xFFFFFFFFu;

    while (WaitForSingleObject(g_svc_stop, 1000) == WAIT_TIMEOUT) {
        DWORD active_sess = WTSGetActiveConsoleSessionId();
        int need_spawn = 0;
        if (child) {
            if (WaitForSingleObject(child, 0) == WAIT_OBJECT_0 || active_sess != cur_sess) {
                TerminateProcess(child, 0);
                CloseHandle(child);
                child = NULL;
            }
        }
        if (!child && active_sess != 0xFFFFFFFFu) need_spawn = 1;
        if (need_spawn) {
            child = spawn_system_console_host(active_sess);
            if (child) cur_sess = active_sess;
        }
    }

    if (child) {
        TerminateProcess(child, 0);
        CloseHandle(child);
    }
    if (g_svc_stop) { CloseHandle(g_svc_stop); g_svc_stop = NULL; }
    g_svc_status.dwCurrentState = SERVICE_STOPPED;
    SetServiceStatus(g_svc_handle, &g_svc_status);
}

int32_t bd_service_run(void) {
    SERVICE_TABLE_ENTRYW tbl[] = {
        { (LPWSTR)BD_SVC_NAME, bd_svc_main },
        { NULL, NULL }
    };
    return StartServiceCtrlDispatcherW(tbl) ? 0 : -1;
}

// action: 0 = status (0=not installed, 1=stopped, 2=running), 1 = install & start, 2 = stop & uninstall.
int32_t bd_service_manage(int32_t action) {
    DWORD access = (action == 0) ? SC_MANAGER_CONNECT : SC_MANAGER_ALL_ACCESS;
    SC_HANDLE scm = OpenSCManagerW(NULL, NULL, access);
    if (!scm) return -1;

    if (action == 0) {
        SC_HANDLE svc = OpenServiceW(scm, BD_SVC_NAME, SERVICE_QUERY_STATUS);
        if (!svc) { CloseServiceHandle(scm); return 0; }
        SERVICE_STATUS st;
        int32_t res = 1;
        if (QueryServiceStatus(svc, &st) && st.dwCurrentState == SERVICE_RUNNING) res = 2;
        CloseServiceHandle(svc);
        CloseServiceHandle(scm);
        return res;
    }
    if (action == 1) {
        wchar_t exe[MAX_PATH] = {0};
        GetModuleFileNameW(NULL, exe, MAX_PATH);
        wchar_t bin_path[MAX_PATH + 32];
        _snwprintf(bin_path, MAX_PATH + 32, L"\"%ls\" service run", exe);
        SC_HANDLE svc = OpenServiceW(scm, BD_SVC_NAME, SERVICE_ALL_ACCESS);
        if (!svc) {
            svc = CreateServiceW(scm, BD_SVC_NAME, L"BloodDesk Remote Host (Lock Screen & UAC)",
                SERVICE_ALL_ACCESS, SERVICE_WIN32_OWN_PROCESS, SERVICE_AUTO_START,
                SERVICE_ERROR_NORMAL, bin_path, NULL, NULL, NULL, NULL, NULL);
        } else {
            ChangeServiceConfigW(svc, SERVICE_WIN32_OWN_PROCESS, SERVICE_AUTO_START,
                SERVICE_ERROR_NORMAL, bin_path, NULL, NULL, NULL, NULL, NULL, NULL);
        }
        if (!svc) { CloseServiceHandle(scm); return -2; }
        // Enable SoftwareSASGeneration policy so SendSAS(FALSE) works for Ctrl+Alt+Del on Lock Screen!
        HKEY hk = NULL;
        if (RegCreateKeyExW(HKEY_LOCAL_MACHINE, L"SOFTWARE\\Microsoft\\Windows\\CurrentVersion\\Policies\\System",
                0, NULL, 0, KEY_SET_VALUE, NULL, &hk, NULL) == ERROR_SUCCESS) {
            DWORD val = 1;
            RegSetValueExW(hk, L"SoftwareSASGeneration", 0, REG_DWORD, (const BYTE *)&val, sizeof(val));
            RegCloseKey(hk);
        }
        StartServiceW(svc, 0, NULL);
        CloseServiceHandle(svc);
        CloseServiceHandle(scm);
        return 0;
    }
    if (action == 2) {
        SC_HANDLE svc = OpenServiceW(scm, BD_SVC_NAME, SERVICE_ALL_ACCESS);
        if (!svc) { CloseServiceHandle(scm); return 0; }
        SERVICE_STATUS st;
        ControlService(svc, SERVICE_CONTROL_STOP, &st);
        Sleep(400);
        BOOL del = DeleteService(svc);
        CloseServiceHandle(svc);
        CloseServiceHandle(scm);
        return del ? 0 : -3;
    }
    CloseServiceHandle(scm);
    return -1;
}

// Enables UTF-8 + 24-bit ANSI VT100 styling & sets custom terminal window title when attached to a real console TTY.
// Returns 1 on interactive TTY, 0 when redirected/piped (keeps --json & scripts 100% clean plain text).
int32_t bd_term_init(void) {
    HANDLE hOut = GetStdHandle(STD_OUTPUT_HANDLE);
    if (!hOut || hOut == INVALID_HANDLE_VALUE) return 0;
    DWORD mode = 0;
    if (!GetConsoleMode(hOut, &mode)) return 0;
    if (getenv("NO_COLOR") != NULL) return 0;
    SetConsoleOutputCP(65001u);
    SetConsoleMode(hOut, mode | 0x0004u /* ENABLE_VIRTUAL_TERMINAL_PROCESSING */);
    SetConsoleTitleW(L"BloodDesk CLI");
    return 1;
}

// Resolves an IPv4 hostname (e.g. "localhost", "relay.example.com") via OS getaddrinfo into 4 octets.
int32_t bd_resolve_ipv4(const uint8_t *host, size_t host_len, uint8_t *out_ip4) {
    if (!host || host_len == 0 || host_len > 253u || !out_ip4) return -1;
    char hbuf[256];
    memcpy(hbuf, host, host_len);
    hbuf[host_len] = '\0';
    WSADATA wsa;
    WSAStartup(MAKEWORD(2, 2), &wsa);
    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_INET;
    hints.ai_socktype = SOCK_STREAM;
    struct addrinfo *res = NULL;
    if (getaddrinfo(hbuf, NULL, &hints, &res) != 0 || !res) return -2;
    struct sockaddr_in *sin = (struct sockaddr_in *)res->ai_addr;
    memcpy(out_ip4, &sin->sin_addr, 4u);
    freeaddrinfo(res);
    return 0;
}
