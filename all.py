#!/usr/bin/env python3
"""
obj2mesh GUI  -  gaya AssetBundle Extractor
  * Buka BANYAK file .assets/.bundle sekaligus (tab per file, drag & drop banyak file)
  * Daftar semua asset (Name / Type / Path ID / Size) + filter tipe + pencarian
  * Hierarki GameObject + daftar komponen
  * Editor field (Data) di sisi kanan, bisa edit nilai, ikuti PPtr
  * Array: tambah item, duplikat, hapus, geser naik/turun
  * SISTEM PLUGIN import/export:
        - Texture2D : png / jpg / bmp / tga / webp
        - Mesh (3D) : .obj / .dae (mode rotasi node DAE di Tools > Opsi import 3D)
        - plugin tambahan: taruh file .py di folder  plugins/  di samping skrip ini
  * Drag & drop: .assets/.bundle -> dibuka, .obj / gambar -> di-import ke asset terpilih,
    .dat -> Import Raw ke asset terpilih (ditanya dulu)
  * Export Raw / Import Raw (data mentah asset, seperti UABE; format .dat)

Butuh:    pip install UnityPy tkinterdnd2 numpy pillow moderngl
(tkinterdnd2 opsional; di Windows bisa juga:  pip install windnd)
Jalankan: python obj2mesh_gui.py

---------------------------------------------------------------------------
Contoh plugin eksternal  (plugins/contoh.py):

    class TextAssetPlugin(Plugin):
        name = "TextAsset"
        type_name = "TextAsset"
        description = "Import/export TextAsset sebagai .txt"
        default_ext = ".txt"
        import_exts = (".txt",)
        import_filetypes = [("Teks", "*.txt")]
        export_filetypes = [("Teks", "*.txt")]

        def export_asset(self, app, obj, path):
            t = obj.read()
            with open(path, "w", encoding="utf-8") as f:
                f.write(t.m_Script)

        def import_asset(self, app, obj, path, interactive=True, confirm_target=False):
            tree = obj.read_typetree()
            with open(path, "r", encoding="utf-8") as f:
                tree["m_Script"] = f.read()
            obj.save_typetree(tree)
            return None, "TextAsset diganti"

    PLUGINS = [TextAssetPlugin()]
---------------------------------------------------------------------------
"""
import copy
import importlib.util
import json
import math
import os
import re
import shutil
import struct
import sys
import tkinter as tk
from tkinter import filedialog, messagebox, simpledialog, ttk

try:
    import UnityPy  # noqa: F401
except ImportError:
    _r = tk.Tk()
    _r.withdraw()
    messagebox.showerror("UnityPy belum terpasang",
                         "Buka Command Prompt lalu jalankan:\n\npip install UnityPy")
    sys.exit(1)

# ---- preview (numpy/pillow wajib, moderngl opsional) ----------------------
_PREVIEW_ERR = ""
try:
    import numpy as np
    from PIL import Image, ImageDraw, ImageTk
except Exception as _pe:   # numpy/pillow belum terpasang
    np = Image = ImageDraw = ImageTk = None
    _PREVIEW_ERR = str(_pe)
try:
    import moderngl
except Exception:   # tidak terpasang -> software renderer
    moderngl = None

# ============================== PREVIEW PANEL ==============================
# (dulunya preview_panel.py)
# Kontrol 3D : klik objek = select + gizmo | drag tengah = orbit | scroll = zoom | Ctrl+Z = undo
# Kontrol tex: scroll = zoom | drag = geser | klik dua kali = pas layar
MAIN_SLOTS = ("_MainTex", "_BaseMap", "_BaseColorMap", "_Diffuse", "_DiffuseTex",
              "_Albedo", "_AlbedoTex", "_Texture", "_MainTexture", "_BaseTex")
SKIP_SLOTS = ("bump", "normal", "mask", "emis", "occl", "detail", "metal", "spec",
              "rough", "lightmap", "cube", "reflect")
MESH_TYPES = ("MeshFilter", "SkinnedMeshRenderer")
REND_TYPES = ("MeshRenderer", "SkinnedMeshRenderer")
TF_TYPES = ("Transform", "RectTransform")
TEX_MODES = ("Warna", "Warna + alpha", "Alpha", "R", "G", "B")
FOV = math.radians(45.0)
VERSION = "v17-blender-gizmo"

# Gizmo ala Blender (ukuran tetap dalam pixel layar)
GZ_AX_LEN = 96
GZ_RING_R = 78
GZ_COL = ("#ff3352", "#8bdc00", "#2890ff")      # X merah, Y hijau, Z biru (warna Blender)
GZ_HI = ("#ffa0ac", "#d2ff80", "#a4ceff")       # warna saat hover / ditarik
GZ_DIM = ("#6e2430", "#46601a", "#20466f")      # sisi belakang ring / bidang
GZ_ORANGE = "#ffa028"


# ============================================================ parser OBJ (hasil export UnityPy)
def _faces(lines, nP, nT, nN):
    iv, it, inn = [], [], []
    for l in lines:
        c = []
        for tk_ in l.split()[1:]:
            a = tk_.split("/")
            vi = int(a[0])
            vi = vi - 1 if vi > 0 else nP + vi
            ti = ni = -1
            if len(a) > 1 and a[1]:
                ti = int(a[1])
                ti = ti - 1 if ti > 0 else nT + ti
            if len(a) > 2 and a[2]:
                ni = int(a[2])
                ni = ni - 1 if ni > 0 else nN + ni
            c.append((vi, ti, ni))
        for k in range(1, len(c) - 1):
            iv.append((c[0][0], c[k][0], c[k + 1][0]))
            it.append((c[0][1], c[k][1], c[k + 1][1]))
            inn.append((c[0][2], c[k][2], c[k + 1][2]))

    def mk(a):
        return np.array(a, dtype=np.int64).reshape(-1, 3)
    return mk(iv), mk(it), mk(inn)


def parse_obj_text(text):
    """-> (P[n,3], T[m,2], N[k,3], [(iv, it, in) per submesh]); index -1 = tidak ada."""
    vl, tl, nl, groups = [], [], [], []
    cur, pend = None, True
    for line in text.split("\n"):
        if line.startswith("v "):
            vl.append(line[2:].split()[:3])
        elif line.startswith("vt "):
            q = line[3:].split()[:2]
            tl.append(q if len(q) == 2 else [q[0], "0"])
        elif line.startswith("vn "):
            nl.append(line[3:].split()[:3])
        elif line.startswith("f "):
            if pend or cur is None:
                cur = []
                groups.append(cur)
                pend = False
            cur.append(line)
        elif line.startswith(("g ", "usemtl ", "o ")):
            pend = True
    P = np.array(vl, dtype=np.float64).reshape(-1, 3)
    T = np.array(tl, dtype=np.float64).reshape(-1, 2)
    N = np.array(nl, dtype=np.float64).reshape(-1, 3)
    return P, T, N, [_faces(g, len(P), len(T), len(N)) for g in groups]


def quat_mat(x, y, z, w):
    n = math.sqrt(x * x + y * y + z * z + w * w) or 1.0
    x, y, z, w = x / n, y / n, z / n, w / n
    return np.array([[1 - 2 * (y * y + z * z), 2 * (x * y - z * w), 2 * (x * z + y * w)],
                     [2 * (x * y + z * w), 1 - 2 * (x * x + z * z), 2 * (y * z - x * w)],
                     [2 * (x * z - y * w), 2 * (y * z + x * w), 1 - 2 * (x * x + y * y)]])


def mx_vec(v):
    """Unity (kiri) <-> ruang preview (x dicerminkan)."""
    return np.array([-v[0], v[1], v[2]], dtype=float)


def mx_mat(A):
    B = np.array(A, dtype=float)
    B[0, 1:] *= -1.0
    B[1:, 0] *= -1.0
    return B


def mat_quat(R):
    t = R[0, 0] + R[1, 1] + R[2, 2]
    if t > 0:
        s = math.sqrt(t + 1.0) * 2
        w, x, y, z = 0.25 * s, (R[2, 1] - R[1, 2]) / s, (R[0, 2] - R[2, 0]) / s, (R[1, 0] - R[0, 1]) / s
    elif R[0, 0] > R[1, 1] and R[0, 0] > R[2, 2]:
        s = math.sqrt(1.0 + R[0, 0] - R[1, 1] - R[2, 2]) * 2
        w, x, y, z = (R[2, 1] - R[1, 2]) / s, 0.25 * s, (R[0, 1] + R[1, 0]) / s, (R[0, 2] + R[2, 0]) / s
    elif R[1, 1] > R[2, 2]:
        s = math.sqrt(1.0 + R[1, 1] - R[0, 0] - R[2, 2]) * 2
        w, x, y, z = (R[0, 2] - R[2, 0]) / s, (R[0, 1] + R[1, 0]) / s, 0.25 * s, (R[1, 2] + R[2, 1]) / s
    else:
        s = math.sqrt(1.0 + R[2, 2] - R[0, 0] - R[1, 1]) * 2
        w, x, y, z = (R[1, 0] - R[0, 1]) / s, (R[0, 2] + R[2, 0]) / s, (R[1, 2] + R[2, 1]) / s, 0.25 * s
    n = math.sqrt(x * x + y * y + z * z + w * w) or 1.0
    return {"x": x / n, "y": y / n, "z": z / n, "w": w / n}


def axis_angle_mat(a, ang):
    a = np.asarray(a, dtype=float)
    a = a / (np.linalg.norm(a) or 1.0)
    K = np.array([[0, -a[2], a[1]], [a[2], 0, -a[0]], [-a[1], a[0], 0]])
    return np.eye(3) + math.sin(ang) * K + (1.0 - math.cos(ang)) * (K @ K)


def perp_basis(a):
    t = np.array([1.0, 0.0, 0.0]) if abs(a[0]) < 0.9 else np.array([0.0, 1.0, 0.0])
    u = np.cross(a, t)
    u /= np.linalg.norm(u)
    return u, np.cross(a, u)


def seg_dist(px, py, ax, ay, bx, by):
    dx, dy = bx - ax, by - ay
    l2 = dx * dx + dy * dy
    t = 0.0 if l2 < 1e-9 else max(0.0, min(1.0, ((px - ax) * dx + (py - ay) * dy) / l2))
    return math.hypot(px - (ax + t * dx), py - (ay + t * dy))


def in_quad(px, py, pts):
    sign = 0
    for k in range(len(pts)):
        ax, ay = pts[k]
        bx, by = pts[(k + 1) % len(pts)]
        cr = (bx - ax) * (py - ay) - (by - ay) * (px - ax)
        if abs(cr) < 1e-9:
            continue
        sg = 1 if cr > 0 else -1
        if sign == 0:
            sign = sg
        elif sg != sign:
            return False
    return True


def tex_slots(tree):
    """[(slot, pptr, (sx,sy), (ox,oy))] semua texture di material."""
    if not isinstance(tree, dict):
        return []
    sp = tree.get("m_SavedProperties") or {}
    te = sp.get("m_TexEnvs") or []
    items = []
    if isinstance(te, dict):
        items = list(te.items())
    else:
        for d in te:
            if isinstance(d, dict):
                items.append((d.get("first", "tex"), d.get("second", d)))
            elif isinstance(d, (list, tuple)) and len(d) == 2:
                items.append((d[0], d[1]))
    out = []
    for name, tv in items:
        if not isinstance(tv, dict):
            continue
        tp = tv.get("m_Texture")
        if isinstance(tp, dict) and tp.get("m_PathID", 0):
            sc, of = tv.get("m_Scale") or {}, tv.get("m_Offset") or {}
            out.append((str(name), tp, (sc.get("x", 1.0), sc.get("y", 1.0)),
                        (of.get("x", 0.0), of.get("y", 0.0))))
    return out


def pick_slot(slots):
    for want in MAIN_SLOTS:
        for s in slots:
            if s[0] == want:
                return s
    for s in slots:
        if not any(k in s[0].lower() for k in SKIP_SLOTS):
            return s
    return slots[0] if slots else None


def rot_matrix(yaw, pitch):
    cy, sy, cp, sp = math.cos(yaw), math.sin(yaw), math.cos(pitch), math.sin(pitch)
    return (np.array([[1, 0, 0], [0, cp, -sp], [0, sp, cp]]) @
            np.array([[cy, 0, sy], [0, 1, 0], [-sy, 0, cy]]))


# ============================================================ renderer GPU (moderngl)
class GLView:
    VS = """
    #version 330
    uniform mat4 mvp;
    uniform mat3 nmat;
    uniform mat4 model;      // transform sementara (gizmo) khusus segitiga terpilih
    uniform mat3 nmodel;
    in vec3 in_pos;
    in vec3 in_nrm;
    in vec2 in_uv;
    in float in_selected;
    out vec3 v_nrm;
    out vec2 v_uv;
    out float v_selected;
    void main() {
        vec3 pos = in_pos;
        vec3 nrm = in_nrm;
        if (in_selected > 0.5) {
            pos = (model * vec4(pos, 1.0)).xyz;
            nrm = nmodel * nrm;
        }
        v_nrm = nmat * nrm;
        v_uv = in_uv;
        v_selected = in_selected;
        gl_Position = mvp * vec4(pos, 1.0);
    }"""
    FS = """
    #version 330
    uniform sampler2D tex;
    uniform int use_tex;
    in vec3 v_nrm;
    in vec2 v_uv;
    in float v_selected;
    out vec4 f_color;
    void main() {
        vec3 n = normalize(v_nrm);
        if (n.z < 0.0) n = -n;                       // dua sisi
        vec3 base = use_tex == 1 ? texture(tex, v_uv).rgb : vec3(0.74);
        float l = 0.32 + 0.40 * max(dot(n, normalize(vec3(-0.4, 0.6, 0.7))), 0.0)
                       + 0.33 * n.z;
        float spec = pow(max(n.z, 0.0), 24.0) * 0.08;
        vec3 lit = base * l + vec3(spec);
        if (v_selected < 0.5) lit = mix(vec3(0.17), lit, 0.38);
        f_color = vec4(lit, 1.0);
    }"""

    # ---- outline objek terpilih (gaya Blender), dibuat di GPU resolusi penuh ----
    # pass 1: segitiga terpilih -> mask (MSAA, jadi tepinya sudah lembut)
    MVS = """
    #version 330
    uniform mat4 mvp;
    uniform mat4 model;
    in vec3 in_pos;
    in float in_selected;
    void main() {
        if (in_selected < 0.5) { gl_Position = vec4(2.0, 2.0, 2.0, 1.0); return; }
        gl_Position = mvp * (model * vec4(in_pos, 1.0));
    }"""
    MFS = """
    #version 330
    out vec4 f_color;
    void main() { f_color = vec4(1.0); }"""
    # pass 2: quad layar penuh, ambil tepi luar mask (tebal ~2 px, anti-alias) lalu blend
    OVS = """
    #version 330
    in vec2 p;
    void main() { gl_Position = vec4(p, 0.0, 1.0); }"""
    OFS = """
    #version 330
    uniform sampler2D mask;
    uniform vec2 size;
    uniform vec3 color;
    out vec4 f_color;
    void main() {
        vec2 px = gl_FragCoord.xy;
        float c = texture(mask, px / size).r;
        float a = 0.0;
        for (int dx = -3; dx <= 3; dx++) {
            for (int dy = -3; dy <= 3; dy++) {
                vec2 o = vec2(float(dx), float(dy));
                float w = clamp(2.5 - length(o), 0.0, 1.0);
                if (w > 0.0) a = max(a, texture(mask, (px + o) / size).r * w);
            }
        }
        float alpha = clamp(a - c, 0.0, 1.0);
        if (alpha <= 0.0) discard;
        f_color = vec4(color, alpha);
    }"""

    def __init__(self):
        self.ctx = moderngl.create_standalone_context()
        self.prog = self.ctx.program(vertex_shader=self.VS, fragment_shader=self.FS)
        self.vbo = self.vao = self.vao_mask = None
        self.ranges, self.textures = [], {}
        self.radius = 1.0
        self.size = None
        self.fbo_ms = self.fbo = None
        self.mask_ms = self.mask_fbo = self.mask_tex = None
        self._data = self._order = self.base = None
        self.has_sel = False
        self.outline_ok = False
        self.outline_err = ""
        try:
            self.prog_mask = self.ctx.program(vertex_shader=self.MVS, fragment_shader=self.MFS)
            self.prog_ol = self.ctx.program(vertex_shader=self.OVS, fragment_shader=self.OFS)
            self.prog_ol["color"].value = (1.0, 160.0 / 255.0, 40.0 / 255.0)    # GZ_ORANGE
            quad = self.ctx.buffer(np.array([-1, -1, 1, -1, -1, 1, 1, 1], dtype="f4").tobytes())
            self.vao_quad = self.ctx.vertex_array(self.prog_ol, [(quad, "2f", "p")])
        except Exception as e:     # shader outline gagal -> panel pakai outline CPU
            self.prog_mask = self.prog_ol = self.vao_quad = None
            self.outline_err = str(e)[:100]

    def _make_mask_vao(self):
        if self.prog_mask is None or self.vbo is None:
            return
        try:    # layout sama: pos(12) + nrm/uv dilewati (20 byte) + selected(4)
            self.vao_mask = self.ctx.vertex_array(self.prog_mask, [(self.vbo, "3f 20x 1f",
                                                                    "in_pos", "in_selected")])
        except Exception as e:
            self.vao_mask = None
            self.outline_err = str(e)[:100]

    def update_selected(self, sel):
        """Ganti hanya flag 'terpilih' (geometri & texture tidak diupload ulang)."""
        selected = np.asarray(sel, dtype=np.float32)
        self._data[:, :, 8] = selected[self._order, None]
        self.vbo.write(self._data.tobytes())
        self.has_sel = bool(selected.any())
        if self.has_sel and self.vao_mask is None:
            self._make_mask_vao()

    def _release(self):
        for o in [self.vbo, self.vao, self.vao_mask] + list(self.textures.values()):
            try:
                o.release()
            except Exception:
                pass
        self.vbo = self.vao = self.vao_mask = None
        self.ranges, self.textures = [], {}

    def set_geometry(self, geo):
        self._release()
        ctx = self.ctx
        tid = geo["tid"]
        order = np.argsort(tid, kind="stable")
        n = len(order)
        data = np.empty((n, 3, 9), np.float32)
        data[:, :, 0:3] = (geo["tri"] - geo["center"])[order]
        data[:, :, 3:6] = geo["nrm"][order]
        data[:, :, 6:8] = geo["uv"][order]
        selected = np.asarray(geo.get("selected", np.ones(len(geo["tri"]), dtype=bool)), dtype=np.float32)
        data[:, :, 8] = selected[order, None]
        self.vbo = ctx.buffer(data.tobytes())
        self.vao = ctx.vertex_array(self.prog, [(self.vbo, "3f 3f 2f 1f",
                                                 "in_pos", "in_nrm", "in_uv", "in_selected")])
        self.has_sel = bool(selected.any())
        self.vao_mask = None
        self._data, self._order = data, order       # untuk update_selected()
        self.base = geo.get("base")                  # token geometri dasar (cache scene)
        if self.has_sel:
            self._make_mask_vao()
        ts = tid[order]
        uniq = np.unique(ts)
        starts = np.searchsorted(ts, uniq, side="left")
        ends = np.searchsorted(ts, uniq, side="right")
        self.ranges = [(int(t), int(a) * 3, int(b - a) * 3)
                       for t, a, b in zip(uniq, starts, ends)]
        for i, arr in enumerate(geo["tex"]):
            h, w = arr.shape[:2]
            tx = ctx.texture((w, h), 3, np.ascontiguousarray(arr[::-1]).tobytes())
            tx.build_mipmaps()
            tx.filter = (moderngl.LINEAR_MIPMAP_LINEAR, moderngl.LINEAR)
            try:
                tx.anisotropy = 8.0
            except Exception:
                pass
            tx.repeat_x = tx.repeat_y = True
            self.textures[i] = tx
        self.radius = geo["radius"]

    def _fbos(self, w, h):
        if self.size == (w, h):
            return
        ctx = self.ctx
        for f in (self.fbo_ms, self.fbo, self.mask_ms, self.mask_fbo, self.mask_tex):
            try:
                if f is not None:
                    f.release()
            except Exception:
                pass
        self.mask_ms = self.mask_fbo = self.mask_tex = None
        self.fbo = ctx.framebuffer(ctx.renderbuffer((w, h)))
        try:
            self.fbo_ms = ctx.framebuffer(ctx.renderbuffer((w, h), samples=4),
                                          ctx.depth_renderbuffer((w, h), samples=4))
        except Exception:
            self.fbo_ms = ctx.framebuffer(ctx.renderbuffer((w, h)),
                                          ctx.depth_renderbuffer((w, h)))
        self.size = (w, h)
        if self.prog_mask is not None:
            try:
                self.mask_tex = ctx.texture((w, h), 4)
                self.mask_tex.filter = (moderngl.NEAREST, moderngl.NEAREST)
                self.mask_tex.repeat_x = self.mask_tex.repeat_y = False
                self.mask_fbo = ctx.framebuffer([self.mask_tex])
                try:
                    self.mask_ms = ctx.framebuffer(ctx.renderbuffer((w, h), components=4, samples=4))
                except Exception:
                    self.mask_ms = ctx.framebuffer(ctx.renderbuffer((w, h), components=4))
            except Exception as e:
                self.mask_ms = self.mask_fbo = self.mask_tex = None
                self.outline_err = str(e)[:100]

    def render(self, w, h, yaw, pitch, zoom, pan, xform=None):
        ctx = self.ctx
        self._fbos(w, h)
        d = self.radius * 2.8 / zoom
        R = rot_matrix(yaw, pitch)
        view = np.eye(4)
        view[:3, :3] = R
        pivot_view = R @ np.asarray(pan, dtype=float)
        view[:3, 3] = [-pivot_view[0], -pivot_view[1], -pivot_view[2] - d]
        near, far = max(self.radius * 0.005, 1e-6), d + self.radius * 6.0
        f = 1.0 / math.tan(FOV / 2)
        P = np.array([[f * h / w, 0, 0, 0], [0, f, 0, 0],
                      [0, 0, (far + near) / (near - far), 2 * far * near / (near - far)],
                      [0, 0, -1, 0]])
        mvp_b = (P @ view).T.astype("f4").tobytes()
        self.prog["mvp"].write(mvp_b)
        self.prog["nmat"].write(R.T.astype("f4").tobytes())
        if xform is None:
            A, b = np.eye(3), np.zeros(3)
        else:
            A, b = xform
        M4 = np.eye(4)
        M4[:3, :3] = A
        M4[:3, 3] = b
        model_b = M4.T.astype("f4").tobytes()
        self.prog["model"].write(model_b)
        try:
            NM = np.linalg.inv(A).T
        except Exception:
            NM = np.eye(3)
        self.prog["nmodel"].write(NM.T.astype("f4").tobytes())
        self.fbo_ms.use()
        self.fbo_ms.clear(0.17, 0.17, 0.17, 1.0)
        ctx.enable(moderngl.DEPTH_TEST)
        ctx.disable(moderngl.CULL_FACE)
        for t, first, count in self.ranges:
            tx = self.textures.get(t)
            if tx is not None:
                tx.use(0)
                self.prog["tex"].value = 0
            self.prog["use_tex"].value = 1 if tx is not None else 0
            self.vao.render(moderngl.TRIANGLES, vertices=count, first=first)
        ctx.copy_framebuffer(self.fbo, self.fbo_ms)
        self.outline_ok = False
        if self.vao_mask is not None and self.mask_fbo is not None and self.has_sel:
            try:
                self.prog_mask["mvp"].write(mvp_b)
                self.prog_mask["model"].write(model_b)
                self.mask_ms.use()
                self.mask_ms.clear(0.0, 0.0, 0.0, 0.0)
                ctx.disable(moderngl.DEPTH_TEST)
                self.vao_mask.render(moderngl.TRIANGLES)
                ctx.copy_framebuffer(self.mask_fbo, self.mask_ms)      # resolve MSAA -> texture
                self.fbo.use()
                self.mask_tex.use(1)
                self.prog_ol["mask"].value = 1
                self.prog_ol["size"].value = (float(w), float(h))
                ctx.enable(moderngl.BLEND)
                ctx.blend_func = moderngl.SRC_ALPHA, moderngl.ONE_MINUS_SRC_ALPHA
                self.vao_quad.render(moderngl.TRIANGLE_STRIP)
                ctx.disable(moderngl.BLEND)
                self.outline_ok = True
            except Exception as e:
                self.outline_err = str(e)[:100]
                try:
                    ctx.disable(moderngl.BLEND)
                except Exception:
                    pass
        data = self.fbo.read(components=3, alignment=1)
        return Image.frombytes("RGB", (w, h), data).transpose(Image.FLIP_TOP_BOTTOM)


# ============================================================ renderer software (cadangan)
def _tex_tri(img, xs, ys, uv, tex, shade):
    w, h = img.size
    x0, x1 = max(int(xs.min()), 0), min(int(xs.max()) + 1, w - 1)
    y0, y1 = max(int(ys.min()), 0), min(int(ys.max()) + 1, h - 1)
    if x1 < x0 or y1 < y0:
        return
    d = (ys[1] - ys[2]) * (xs[0] - xs[2]) + (xs[2] - xs[1]) * (ys[0] - ys[2])
    if abs(d) < 1e-9:
        return
    PX, PY = np.meshgrid(np.arange(x0, x1 + 1) + 0.5, np.arange(y0, y1 + 1) + 0.5)
    l0 = ((ys[1] - ys[2]) * (PX - xs[2]) + (xs[2] - xs[1]) * (PY - ys[2])) / d
    l1 = ((ys[2] - ys[0]) * (PX - xs[2]) + (xs[0] - xs[2]) * (PY - ys[2])) / d
    l2 = 1 - l0 - l1
    m = (l0 >= 0) & (l1 >= 0) & (l2 >= 0)
    if not m.any():
        return
    th, tw = tex.shape[:2]
    u = l0 * uv[0, 0] + l1 * uv[1, 0] + l2 * uv[2, 0]
    v = l0 * uv[0, 1] + l1 * uv[1, 1] + l2 * uv[2, 1]
    tx = ((u % 1.0) * (tw - 1)).astype(int)
    ty = ((1.0 - (v % 1.0)) * (th - 1)).astype(int)
    box = (x0, y0, x1 + 1, y1 + 1)
    reg = np.array(img.crop(box))
    reg[m] = np.clip(tex[ty, tx][m] * shade, 0, 255).astype(np.uint8)
    img.paste(Image.fromarray(reg), (x0, y0))


def soft_render(geo, w, h, cap, fast, yaw, pitch, zoom, pan, xform=None):
    N = len(geo["tri"])
    sel = np.arange(N) if N <= cap else np.linspace(0, N - 1, cap).astype(int)
    R = rot_matrix(yaw, pitch)
    base = geo["tri"][sel] - geo["center"]
    if xform is not None:
        A_, b_ = xform
        sm_ = np.asarray(geo.get("selected", np.ones(N, dtype=bool)), dtype=bool)[sel]
        if sm_.any():
            base = base.copy()
            base[sm_] = base[sm_] @ A_.T + b_
    tri = (base - np.asarray(pan, dtype=float)) @ R.T
    k = min(w, h) * 0.45 / geo["radius"] * zoom
    uv, tid, textures = geo["uv"][sel], geo["tid"][sel], geo["tex"]
    X = w / 2 + tri[:, :, 0] * k
    Y = h / 2 - tri[:, :, 1] * k
    n = np.cross(tri[:, 1] - tri[:, 0], tri[:, 2] - tri[:, 0])
    ln = np.linalg.norm(n, axis=1)
    ln[ln == 0] = 1.0
    shade = 0.35 + 0.65 * np.abs(n[:, 2] / ln)
    uvc = uv.mean(axis=1)
    col = np.full((len(tri), 3), 190.0)
    for t in np.unique(tid):
        if t < 0:
            continue
        m = tid == t
        tex = textures[t]
        th, tw = tex.shape[:2]
        tx = ((uvc[m, 0] % 1.0) * (tw - 1)).astype(int)
        ty = ((1.0 - (uvc[m, 1] % 1.0)) * (th - 1)).astype(int)
        col[m] = tex[ty, tx]
    col = col * shade[:, None]
    ghost = ~np.asarray(geo.get("selected", np.ones(N, dtype=bool)), dtype=bool)[sel]
    if ghost.any():
        # Ghosted reference meshes: fade their colors toward the preview background.
        col[ghost] = col[ghost] * 0.38 + np.array([43.0, 43.0, 43.0]) * 0.62
    col = np.clip(col, 0, 255).astype(np.uint8)
    area = 0.5 * np.abs((X[:, 1] - X[:, 0]) * (Y[:, 2] - Y[:, 0])
                        - (X[:, 2] - X[:, 0]) * (Y[:, 1] - Y[:, 0]))
    big = set()
    if not fast:
        selected_mask = np.asarray(geo.get("selected", np.ones(N, dtype=bool)), dtype=bool)[sel]
        cand = np.where((area > 300) & (tid >= 0) & selected_mask)[0]
        if len(cand) > 250:
            cand = cand[np.argsort(-area[cand])[:250]]
        big = set(cand.tolist())
    order = np.argsort(tri[:, :, 2].mean(axis=1)).tolist()
    Xl, Yl, Cl = X.tolist(), Y.tolist(), col.tolist()
    img = Image.new("RGB", (w, h), (43, 43, 43))
    dr = ImageDraw.Draw(img)
    for i in order:
        if i in big:
            _tex_tri(img, X[i], Y[i], uv[i], textures[tid[i]], shade[i])
        else:
            dr.polygon([(Xl[i][0], Yl[i][0]), (Xl[i][1], Yl[i][1]), (Xl[i][2], Yl[i][2])],
                       fill=tuple(Cl[i]))
    return img


def _checker(w, h):
    yy, xx = np.mgrid[0:h, 0:w]
    a = np.where(((xx // 8 + yy // 8) % 2) == 0, 92, 68).astype(np.uint8)
    return Image.fromarray(np.stack([a, a, a], -1))


# ============================================================ panel
class PreviewPanel(ttk.Frame):
    def __init__(self, parent, app, read_tree):
        super().__init__(parent)
        self.app, self.read_tree = app, read_tree
        self.pid, self.dirty = None, False
        self.yaw, self.pitch, self.zoom, self.pan = 0.6, -0.3, 1.0, np.zeros(3, dtype=float)
        self.geo, self.textures = None, []   # textures: [(label, (objs, pid))]
        self.missing, self.errors = set(), []
        self.missing_mesh, self.mesh_comps = set(), 0
        self.gl, self._gl_failed, self._gl_dirty, self._gl_mode = None, False, False, False
        self._gl_err = ""
        self._mesh_cache, self._tex_cache, self._full_cache = {}, {}, {}
        self._tt, self._uidx = {}, {}
        self._job = 0                 # nomor job pemuatan preview (untuk membatalkan yang lama)
        self._scene_cache = {}        # (objs, root GO) -> parts + geometri dasar
        self._photo3, self._photot = None, None
        self._drag, self._pend, self._want_fast, self._cfg = None, None, False, None
        # Transform gizmo: shown by double-right-click; orange dot marks object origin.
        self._gizmo_visible = False
        self._gizmo_drag = None
        self._geo_transform_base = None
        self._transform_undo = []
        self._undoing_transform = False
        self._preview_tf_id = None
        self._preview_base_pos = np.zeros(3, dtype=float)
        self._preview_pos_delta = np.zeros(3, dtype=float)
        self._scene_mode = False
        self._selected_go = None
        self._preview_root = None
        # First-person navigation state (Unity-style right-click + WASD).
        self._fly_active = False
        self._fly_keys = set()
        self._fly_speed = 1.8
        self._fly_last = None
        self._fly_after = None
        self._fly_mouse = None
        # Gizmo ala Blender
        self._tool = tk.StringVar(value="move")
        self._hover = None
        self._click = None          # (x, y) saat tombol kiri ditekan di area kosong
        self._owner_pose = None
        self._sel_pts = None
        self._gz_msg = ""
        self._live = {"A": np.eye(3), "d": np.zeros(3)}
        self._acc = (np.eye(3), np.zeros(3))   # transform gizmo yang sudah di-commit (geometri tak dibangun ulang)
        self._epoch = 0
        self._base_info = "Pilih GameObject, Mesh atau Texture2D. [%s]" % VERSION
        self.timg_src = self.timg = None
        self.tz, self.tpan, self._tdrag, self._chk = None, [0.0, 0.0], None, None

        top = ttk.Frame(self)
        top.pack(fill="x")
        self.info = tk.StringVar(value=self._base_info)
        ttk.Label(top, textvariable=self.info, padding=(4, 4)).pack(side="left")
        ttk.Button(top, text="Reset", command=self.reset_view).pack(side="right", padx=4)
        for _t, _v in (("Scale (R)", "scale"), ("Rotate (E)", "rotate"), ("Move (W)", "move")):
            ttk.Radiobutton(top, text=_t, value=_v, variable=self._tool,
                            command=self._redraw_overlay).pack(side="right", padx=2)
        self.note = tk.StringVar(value="")
        self.lbl_note = ttk.Label(self, textvariable=self.note, foreground="#b35900",
                                  wraplength=420, justify="left")
        self.lbl_note.pack(fill="x", padx=4)

        # Editor Transform Unity (local position / Euler rotation / local scale).
        self._tf_pid = None
        self._tf_vars = {}
        self.tfbar = ttk.LabelFrame(self, text="Transform GameObject (local)")
        self.tfbar.pack(fill="x", padx=4, pady=(0, 4))
        self._tf_entries = {}
        for row, (label, keys) in enumerate((("Position", ("px", "py", "pz")),
                                              ("Rotation °", ("rx", "ry", "rz")),
                                              ("Scale", ("sx", "sy", "sz")))):
            ttk.Label(self.tfbar, text=label, width=10).grid(row=row, column=0, sticky="w", padx=(4, 2), pady=1)
            for col, key in enumerate(keys, start=1):
                var = tk.StringVar(value="0" if key[0] != "s" else "1")
                self._tf_vars[key] = var
                ent = ttk.Entry(self.tfbar, textvariable=var, width=9)
                ent.grid(row=row, column=col, sticky="ew", padx=2, pady=1)
                ent.bind("<Return>", self._apply_transform_ui)
                self._tf_entries[key] = ent
        ttk.Button(self.tfbar, text="Apply Transform", command=self._apply_transform_ui).grid(
            row=0, column=4, rowspan=3, sticky="ns", padx=5, pady=2)
        self.tfbar.columnconfigure(1, weight=1)
        self.tfbar.columnconfigure(2, weight=1)
        self.tfbar.columnconfigure(3, weight=1)
        self.btn_dep = ttk.Button(self, text="Buka dependency yang belum terbuka",
                                  command=self._open_deps)

        self.nb = ttk.Notebook(self)
        self.nb.pack(fill="both", expand=True)
        self.c3 = tk.Canvas(self.nb, bg="#2b2b2b", highlightthickness=0)
        self.tf = ttk.Frame(self.nb)
        self.nb.add(self.c3, text="Mesh 3D")
        self.nb.add(self.tf, text="Texture2D")
        bar = ttk.Frame(self.tf)
        bar.pack(fill="x", padx=4, pady=4)
        self.cmb = ttk.Combobox(bar, state="readonly")
        self.cmb.pack(side="left", fill="x", expand=True)
        self.cmb.bind("<<ComboboxSelected>>", lambda e: self.show_texture())
        self.cmode = ttk.Combobox(bar, state="readonly", values=TEX_MODES, width=13)
        self.cmode.current(1)
        self.cmode.pack(side="left", padx=(6, 0))
        self.cmode.bind("<<ComboboxSelected>>", lambda e: self._apply_mode())
        self.ct = tk.Canvas(self.tf, bg="#2b2b2b", highlightthickness=0)
        self.ct.pack(fill="both", expand=True)
        self.ct.bind("<Map>", lambda e: self.after(30, self.draw_tex))

        c = self.c3
        # Blender-style: MMB orbit; Shift+MMB pan. Left/right click do not orbit.
        c.bind("<ButtonPress-2>", lambda e: self._press(e, "orbit"))
        c.bind("<B2-Motion>", self._motion)
        c.bind("<ButtonRelease-2>", self._release)
        c.bind("<Enter>", lambda e: c.focus_set())
        # Klik kiri memilih objek; tidak lagi mereset kamera saat double-click.
        c.bind("<ButtonPress-1>", self._gizmo_press)
        c.bind("<Control-z>", self._undo_transform)
        c.bind("<Control-Z>", self._undo_transform)
        c.bind("<B1-Motion>", self._gizmo_motion)
        c.bind("<ButtonRelease-1>", self._gizmo_release)
        c.bind("<Motion>", self._gizmo_hover)
        c.bind("<Leave>", lambda e: self._set_hover(None))
        c.bind("<Escape>", self._gizmo_cancel)
        c.bind("<ButtonPress-3>", self._gizmo_cancel)
        c.bind("<KeyPress-w>", lambda e: self._set_tool("move"))
        c.bind("<KeyPress-e>", lambda e: self._set_tool("rotate"))
        c.bind("<KeyPress-r>", lambda e: self._set_tool("scale"))
        c.bind("<MouseWheel>", lambda e: self._on_wheel(1 if e.delta > 0 else -1))
        c.bind("<Button-4>", lambda e: self._on_wheel(1))
        c.bind("<Button-5>", lambda e: self._on_wheel(-1))
        c.bind("<Configure>", self._on_cfg)

        t = self.ct
        t.bind("<ButtonPress-1>", lambda e: setattr(self, "_tdrag", (e.x, e.y)))
        t.bind("<B1-Motion>", self._tex_motion)
        t.bind("<Double-Button-1>", lambda e: self._tex_fit())
        t.bind("<MouseWheel>", lambda e: self._tex_wheel(1 if e.delta > 0 else -1))
        t.bind("<Button-4>", lambda e: self._tex_wheel(1))
        t.bind("<Button-5>", lambda e: self._tex_wheel(-1))
        t.bind("<Configure>", self._on_cfg)
        self.bind("<Map>", lambda e: self.dirty and self.refresh())

    # ---------------------------------------------------------------- API
    def set_object(self, pid):
        self.pid, self.dirty = pid, True
        if self.winfo_ismapped():
            self.refresh()

    def _open_deps(self):
        try:
            self.app.open_missing_deps()
        finally:
            self.set_object(self.pid)

    def reset_view(self):
        self.yaw, self.pitch, self.zoom, self.pan = 0.6, -0.3, 1.0, np.zeros(3, dtype=float)
        self.redraw()

    # ------------------------------------------------------------ akses data
    def _tree(self, ref):
        objs, pid = ref
        if objs is self.app.all_objs:
            return self.app.tt(pid)
        k = (id(objs), pid)
        if k not in self._tt:
            self._tt[k] = self.read_tree(objs[pid])
        return self._tt[k]

    def _resolve(self, objs, ptr, src_pid):
        """PPtr -> (objs, pid), lintas file lewat dependency. None kalau belum terbuka."""
        pid, fid = ptr.get("m_PathID", 0), ptr.get("m_FileID", 0)
        if not pid:
            return None
        if fid == 0:
            return (objs, pid) if pid in objs else None
        src = objs.get(src_pid)
        sf = getattr(src, "assets_file", None)
        exts = list(getattr(sf, "externals", None) or [])
        if not (1 <= fid <= len(exts)):
            return None
        path = str(getattr(exts[fid - 1], "path", "") or "")
        di = self.app._resolve_ext(path)
        if di is None:
            self.missing.add(os.path.basename(path.replace("\\", "/")) or path)
            return None
        d = self.app.docs[di]
        return (d["all_objs"], pid) if pid in d["all_objs"] else None

    def _comps(self, objs, g):
        out = []
        try:
            t = self._tree((objs, g))
        except Exception:
            return out
        for item in (t.get("m_Component") or []) if isinstance(t, dict) else []:
            ptr = item.get("component", item.get("second")) if isinstance(item, dict) else None
            if self.app._is_ptr(ptr) and ptr.get("m_FileID", 0) == 0 \
                    and ptr.get("m_PathID") in objs:
                out.append((ptr["m_PathID"], objs[ptr["m_PathID"]].type.name))
        return out

    def _go_mesh_mats(self, objs, g):
        mesh, mats, tfp = None, [], None
        for p, n in self._comps(objs, g):
            if n in TF_TYPES and tfp is None:
                tfp = p
            if n not in MESH_TYPES + REND_TYPES:
                continue
            try:
                t = self._tree((objs, p))
            except Exception:
                continue
            if n in MESH_TYPES and self.app._is_ptr(t.get("m_Mesh")):
                self.mesh_comps += 1
                before = set(self.missing)
                r = self._resolve(objs, t["m_Mesh"], p)
                if r is None and t["m_Mesh"].get("m_PathID", 0):
                    new = self.missing - before
                    self.missing_mesh |= new
                    self.missing -= new
                    if not new:
                        self.errors.append("mesh #%s tidak ada di file" % t["m_Mesh"]["m_PathID"])
                mesh = r or mesh
            if n in REND_TYPES:
                # Renderer boleh tidak punya material. Jangan biarkan itu
                # menggagalkan preview geometri: warna default ditangani renderer.
                try:
                    mats = [(objs, m, p) for m in (t.get("m_Materials") or [])
                            if self.app._is_ptr(m)]
                except Exception:
                    mats = []
        return mesh, mats, tfp

    @staticmethod
    def _key(ref):
        objs, pid = ref
        return (id(objs), pid, id(getattr(objs[pid], "data", None)))

    def _mesh(self, ref):
        k = self._key(ref)
        if k not in self._mesh_cache:
            text = ref[0][ref[1]].read().export("obj")
            if isinstance(text, bytes):
                text = text.decode("utf-8", "replace")
            self._mesh_cache[k] = parse_obj_text(text)
        return self._mesh_cache[k]

    def _asset_name(self, ref):
        try:
            return ref[0][ref[1]].peek_name() or "#%d" % ref[1]
        except Exception:
            return "#%d" % ref[1]

    def _decode(self, ref):
        """Texture2D -> PIL RGBA penuh, di-cache."""
        k = self._key(ref)
        if k in self._full_cache:
            return self._full_cache[k]
        tex = ref[0][ref[1]].read()
        img = tex.image
        if img is None:
            raise RuntimeError("tidak bisa didecode")
        fmt = getattr(tex, "m_TextureFormat", "")
        fmt = getattr(fmt, "name", fmt)
        res = (img.convert("RGBA"), str(fmt))
        if len(self._full_cache) > 6:
            self._full_cache.pop(next(iter(self._full_cache)))
        self._full_cache[k] = res
        return res

    def _tex_array(self, ref):
        k = self._key(ref)
        if k not in self._tex_cache:
            arr = None
            try:
                img = self._decode(ref)[0].convert("RGB")
                img.thumbnail((2048, 2048))
                arr = np.asarray(img)
            except Exception as e:
                self.errors.append("%s: %s" % (self._asset_name(ref), str(e)[:90]))
            self._tex_cache[k] = arr
        return self._tex_cache[k]

    # ------------------------------------------------------------ kumpulkan geometri
    def _users_index(self, objs):
        k = (id(objs), len(self.app.docs))
        if k in self._uidx:
            return self._uidx[k]
        idx = {}
        for pid, o in objs.items():
            if o.type.name not in MESH_TYPES:
                continue
            try:
                t = self._tree((objs, pid))
            except Exception:
                continue
            mp = t.get("m_Mesh") if isinstance(t, dict) else None
            if self.app._is_ptr(mp):
                r = self._resolve(objs, mp, pid)
                if r:
                    idx.setdefault((id(r[0]), r[1]), []).append(pid)
        self._uidx[k] = idx
        return idx

    def _mats_for_mesh(self, mesh_ref):
        """Mesh dipilih langsung -> cari komponen yang memakainya (di semua file terbuka)
        lalu ambil material renderer-nya."""
        for d in self.app.docs:
            objs = d["all_objs"]
            users = self._users_index(objs).get((id(mesh_ref[0]), mesh_ref[1]))
            if not users:
                continue
            for u in users:
                try:
                    g = self._tree((objs, u)).get("m_GameObject")
                except Exception:
                    continue
                if self.app._is_ptr(g) and g.get("m_PathID") in objs:
                    _m, mats, _t = self._go_mesh_mats(objs, g["m_PathID"])
                    if mats:
                        return mats
        return []

    def _parts_of(self, owner):
        app = self.app
        if not app.hier_ready:
            app.build_hierarchy()
        objs = app.all_objs
        parts = []

        def walk(g, M, t, depth):
            if depth > 12 or len(parts) > 300:
                return
            M2, t2 = M, t
            try:
                mesh, mats, tfp = self._go_mesh_mats(objs, g)
            except Exception as e:
                # Ignore a broken component/GameObject, not the whole preview tree.
                mesh, mats, tfp = None, [], None
                self.errors.append("GameObject #%s dilewati: %s" % (g, str(e)[:65]))
            if tfp is not None:
                try:
                    tr = app.tt(tfp)
                    lp, lr, ls = (tr.get("m_LocalPosition"), tr.get("m_LocalRotation"),
                                  tr.get("m_LocalScale"))
                    R = quat_mat(lr["x"], lr["y"], lr["z"], lr["w"])
                    S = np.diag([ls["x"], ls["y"], ls["z"]])
                    M2 = M @ R @ S
                    t2 = t + M @ np.array([lp["x"], lp["y"], lp["z"]])
                except Exception:
                    pass
            if g == self._selected_go and self._owner_pose is None:
                self._owner_pose = dict(P=np.array(M, dtype=float), Mw=np.array(M2, dtype=float),
                                        pos=np.array(t2, dtype=float))
            if mesh:
                parts.append(dict(mesh=mesh, M=M2, t=t2, mats=mats, owner=g))
            for c in app.go_children.get(g, []):
                try:
                    walk(c, M2, t2, depth + 1)
                except Exception as e:
                    self.errors.append("Child #%s dilewati: %s" % (c, str(e)[:55]))
                    continue

        walk(owner, np.eye(3), np.zeros(3), 0)
        return parts

    def _add_tex(self, ref, label):
        if ref is not None and ref not in [x[1] for x in self.textures]:
            self.textures.append(("%s  (%s)" % (self._asset_name(ref), label), ref))

    def _mat_texture(self, mat, texlist, texidx):
        """-> (index texture di texlist atau -1, scale, offset)."""
        none = (-1, (1.0, 1.0), (0.0, 0.0))
        if mat is None:
            return none
        objs, ptr, src = mat
        ref = self._resolve(objs, ptr, src)
        if ref is None:
            return none
        slots = tex_slots(self._tree(ref))
        s = pick_slot(slots)
        for sl in slots:
            self._add_tex(self._resolve(ref[0], sl[1], ref[1]), sl[0])
        if s is None:
            return none
        tref = self._resolve(ref[0], s[1], ref[1])
        if tref is None or tref[0][tref[1]].type.name != "Texture2D":
            return -1, s[2], s[3]
        k = (id(tref[0]), tref[1])
        if k not in texidx:
            arr = self._tex_array(tref)
            if arr is None:
                texidx[k] = -1
            else:
                texlist.append(arr)
                texidx[k] = len(texlist) - 1
        return texidx[k], s[2], s[3]

    def _build_geo(self, parts):
        """Build whatever geometry is readable; one broken mesh must not hide the rest."""
        tris, nrms, uvs, tids, selecteds, owners, texlist, texidx = [], [], [], [], [], [], [], {}
        for part in parts:
            mesh_ref = part.get("mesh")
            try:
                P, T, Nn, subs = self._mesh(mesh_ref)
                if not subs or len(P) == 0:
                    self.errors.append("mesh %s kosong (tanpa face)" % self._asset_name(mesh_ref))
                    continue
                M, t = part.get("M", np.eye(3)), part.get("t", np.zeros(3))
                V = P.copy()
                V[:, 0] *= -1
                W = V @ M.T + t
                W[:, 0] *= -1
                try:
                    NM = np.linalg.inv(M).T
                except Exception:
                    NM = np.eye(3)
                NW = None
                if len(Nn):
                    NV = Nn.copy()
                    NV[:, 0] *= -1
                    NW = NV @ NM.T
                    NW[:, 0] *= -1
                    ln = np.linalg.norm(NW, axis=1, keepdims=True)
                    ln[ln == 0] = 1.0
                    NW = NW / ln
                # OBJ without UVs is valid: use neutral UVs and default color.
                Tarr = T if len(T) else np.zeros((1, 2), dtype=float)
                mats = part.get("mats") or []
                for si, (iv, it, inn) in enumerate(subs):
                    try:
                        if len(iv) == 0:
                            continue
                        mat = mats[si] if si < len(mats) else None
                        try:
                            ti, sc, off = self._mat_texture(mat, texlist, texidx)
                        except Exception as e:
                            ti, sc, off = -1, (1.0, 1.0), (0.0, 0.0)
                            self.errors.append("material mesh %s: %s (warna default)" %
                                               (self._asset_name(mesh_ref), str(e)[:60]))
                        if len(T):
                            it = np.clip(np.where(it < 0, 0, it), 0, len(T) - 1)
                            uv = T[it] * np.array(sc) + np.array(off)
                        else:
                            uv = np.zeros((len(iv), 3, 2), dtype=float)
                        p3 = W[iv]
                        fn = np.cross(p3[:, 1] - p3[:, 0], p3[:, 2] - p3[:, 0])
                        ln = np.linalg.norm(fn, axis=1, keepdims=True)
                        ln[ln == 0] = 1.0
                        fn = fn / ln
                        if NW is not None and len(NW):
                            ok = (inn >= 0).all(axis=1)
                            n3 = NW[np.clip(inn, 0, len(NW) - 1)]
                            n3 = np.where(ok[:, None, None], n3, fn[:, None, :])
                        else:
                            n3 = np.repeat(fn[:, None, :], 3, axis=1)
                        tris.append(p3)
                        nrms.append(n3)
                        uvs.append(uv)
                        tids.append(np.full(len(iv), ti, dtype=int))
                        selecteds.append(np.full(len(iv), bool(part.get("selected", True)), dtype=bool))
                        _ow = part.get("owner")
                        owners.append(np.full(len(iv), int(_ow) if _ow is not None else -1, dtype=np.int64))
                    except Exception as e:
                        self.errors.append("submesh %s dilewati: %s" %
                                           (self._asset_name(mesh_ref), str(e)[:65]))
                        continue
            except Exception as e:
                # Critical: skip only this mesh; continue rendering all other parts.
                self.errors.append("mesh %s dilewati: %s" %
                                   (self._asset_name(mesh_ref), str(e)[:90]))
                continue
        if not tris:
            return None
        tri = np.concatenate(tris)
        lo, hi = tri.reshape(-1, 3).min(0), tri.reshape(-1, 3).max(0)
        return dict(tri=tri, nrm=np.concatenate(nrms), uv=np.concatenate(uvs),
                    tid=np.concatenate(tids), selected=np.concatenate(selecteds),
                    owner=np.concatenate(owners), tex=texlist,
                    center=(lo + hi) / 2, radius=(0.5 * float(np.linalg.norm(hi - lo))) or 1.0)

    @staticmethod
    def _quat_to_euler_deg(q):
        # Quaternion (Unity x,y,z,w) -> XYZ Euler degrees for the editable fields.
        x, y, z, w = [float(q.get(k, 0.0)) for k in ("x", "y", "z", "w")]
        n = math.sqrt(x*x + y*y + z*z + w*w) or 1.0
        x, y, z, w = x/n, y/n, z/n, w/n
        sinr = 2.0 * (w*x + y*z)
        cosr = 1.0 - 2.0 * (x*x + y*y)
        rx = math.atan2(sinr, cosr)
        sinp = 2.0 * (w*y - z*x)
        ry = math.copysign(math.pi/2, sinp) if abs(sinp) >= 1 else math.asin(sinp)
        siny = 2.0 * (w*z + x*y)
        cosy = 1.0 - 2.0 * (y*y + z*z)
        rz = math.atan2(siny, cosy)
        return tuple(math.degrees(v) for v in (rx, ry, rz))

    @staticmethod
    def _euler_deg_to_quat(rx, ry, rz):
        # XYZ Euler degrees -> normalized Unity quaternion.
        x, y, z = [math.radians(v) * 0.5 for v in (rx, ry, rz)]
        cx, sx = math.cos(x), math.sin(x)
        cy, sy = math.cos(y), math.sin(y)
        cz, sz = math.cos(z), math.sin(z)
        return {"x": sx*cy*cz - cx*sy*sz,
                "y": cx*sy*cz + sx*cy*sz,
                "z": cx*cy*sz - sx*sy*cz,
                "w": cx*cy*cz + sx*sy*sz}

    def _find_transform_pid(self):
        app = self.app
        pid = self.pid
        if pid not in app.all_objs:
            return None
        owner = app._go_owner_of(pid)
        if owner is None:
            return None
        try:
            gt = app.tt(owner)
            for item in gt.get("m_Component", []) or []:
                ptr = item.get("component", item.get("second")) if isinstance(item, dict) else None
                if not app._is_ptr(ptr):
                    continue
                cpid = ptr.get("m_PathID")
                obj = app.all_objs.get(cpid)
                if obj is not None and obj.type.name in TF_TYPES:
                    return cpid
        except Exception:
            pass
        if app.all_objs[pid].type.name in TF_TYPES:
            return pid
        return None

    def _load_transform_ui(self):
        app = self.app
        tfpid = self._find_transform_pid()
        self._tf_pid = tfpid
        if tfpid is None:
            for ent in self._tf_entries.values():
                ent.configure(state="disabled")
            return
        try:
            tree = app.tt(tfpid)
            pos = tree.get("m_LocalPosition") or {}
            quat = tree.get("m_LocalRotation") or {"x": 0, "y": 0, "z": 0, "w": 1}
            scale = tree.get("m_LocalScale") or {"x": 1, "y": 1, "z": 1}
            rot = self._quat_to_euler_deg(quat)
            vals = {"px": pos.get("x", 0), "py": pos.get("y", 0), "pz": pos.get("z", 0),
                    "rx": rot[0], "ry": rot[1], "rz": rot[2],
                    "sx": scale.get("x", 1), "sy": scale.get("y", 1), "sz": scale.get("z", 1)}
            if self._preview_tf_id != tfpid:
                self._preview_tf_id = tfpid
                self._preview_base_pos = np.array([vals["px"], vals["py"], vals["pz"]], dtype=float)
            self._preview_pos_delta = (np.zeros(3, dtype=float) if self._scene_mode else
                                       np.array([vals["px"], vals["py"], vals["pz"]], dtype=float) - self._preview_base_pos)
            for key, value in vals.items():
                self._tf_vars[key].set("%.9g" % float(value))
                self._tf_entries[key].configure(state="normal")
        except Exception as e:
            self.note.set((self.note.get() + "\n" if self.note.get() else "") +
                          "Transform tidak bisa dibaca: " + str(e)[:100])

    def _apply_root_transform_to_geo(self):
        """Apply selected root Transform to preview geometry while keeping the camera framed.

        The initial position is the preview's reference position. Moving from it offsets the
        mesh and origin together; rotation and scale are applied from the Unity Transform.
        """
        if self.geo is None or self._tf_pid is None:
            return
        try:
            v = {k: float(var.get().strip().replace(",", ".")) for k, var in self._tf_vars.items()}
            # Preserve Unity's X/Y/Z/W ordering explicitly; dict order isn't relied on.
            q = self._euler_deg_to_quat(v["rx"], v["ry"], v["rz"])
            R = quat_mat(q["x"], q["y"], q["z"], q["w"])
            M = R @ np.diag([v["sx"], v["sy"], v["sz"]])
            base = self._geo_transform_base
            if base is None:
                base = {"tri": self.geo["tri"].copy(), "center": np.asarray(self.geo["center"], dtype=float).copy(),
                        "nrm": self.geo["nrm"].copy(), "radius": float(self.geo.get("radius", 1.0))}
                self._geo_transform_base = base
            raw_tri = base["tri"]
            raw_center = np.asarray(base["center"], dtype=float)
            transformed = raw_tri @ M.T
            center = M @ raw_center
            delta = np.array([v["px"], v["py"], v["pz"]], dtype=float) - self._preview_base_pos
            self.geo["tri"] = transformed + delta
            self.geo["center"] = center
            self._preview_pos_delta = delta
            try:
                inv = np.linalg.inv(M)
                normals = base["nrm"] @ inv
                lengths = np.linalg.norm(normals, axis=2, keepdims=True)
                lengths[lengths == 0] = 1.0
                self.geo["nrm"] = normals / lengths
            except Exception:
                pass
            points = transformed.reshape(-1, 3)
            lo, hi = points.min(axis=0), points.max(axis=0)
            self.geo["radius"] = max(float(np.linalg.norm(hi-lo) * 0.5), 1e-4)
            self._gl_dirty = True
        except Exception:
            # Leave preview usable even if an unusual Transform value cannot be interpreted.
            self._preview_pos_delta = np.zeros(3, dtype=float)

    def _apply_transform_ui(self, _event=None, rebuild=True, extra=None):
        app = self.app
        tfpid = self._tf_pid
        if tfpid is None or tfpid not in app.all_objs:
            return "break"
        try:
            vals = {k: float(v.get().strip().replace(",", ".")) for k, v in self._tf_vars.items()}
        except ValueError:
            self.note.set("Transform gagal: semua kolom harus berisi angka.")
            return "break"
        tree = app.tt(tfpid)
        old = {k: dict(tree.get(k) or {}) for k in ("m_LocalPosition", "m_LocalRotation", "m_LocalScale")}
        if not self._undoing_transform:
            snapshot = {k: dict(v) for k, v in old.items()}
            self._transform_undo.append((tfpid, snapshot, extra))
            if len(self._transform_undo) > 100:
                self._transform_undo.pop(0)
        try:
            tree["m_LocalPosition"] = dict(old["m_LocalPosition"], x=vals["px"], y=vals["py"], z=vals["pz"])
            tree["m_LocalRotation"] = dict(old["m_LocalRotation"], **self._euler_deg_to_quat(vals["rx"], vals["ry"], vals["rz"]))
            tree["m_LocalScale"] = dict(old["m_LocalScale"], x=vals["sx"], y=vals["sy"], z=vals["sz"])
            app.all_objs[tfpid].save_typetree(tree)
        except Exception as e:
            try:
                tree.update(old)
                app.all_objs[tfpid].save_typetree(tree)
            except Exception:
                pass
            self.note.set("Transform gagal disimpan: " + str(e)[:140])
            return "break"
        try:
            app._set_dirty(True)
            app._after_edit(tfpid, tree)
        except Exception:
            pass
        if not rebuild:
            return "break"       # gizmo: preview sudah benar lewat matriks, tidak perlu rebuild
        # Data mesh tidak berubah, jadi _mesh_cache dipertahankan (export OBJ itu yang paling berat).
        self._gl_dirty = True
        self.refresh()
        self.note.set("Transform diperbarui realtime di preview. Tekan Save utama untuk menulis ke file.")
        return "break"

    def _undo_transform(self, _event=None):
        if not self._transform_undo or self._tf_pid is None:
            self.note.set("Belum ada perubahan Transform untuk di-undo.")
            return "break"
        tfpid, snapshot, extra = self._transform_undo.pop()
        if tfpid != self._tf_pid or tfpid not in self.app.all_objs:
            self.note.set("Undo dibatalkan: objek Transform sudah berganti.")
            return "break"
        try:
            tree = self.app.tt(tfpid)
            for key, value in snapshot.items():
                tree[key] = dict(value)
            self.app.all_objs[tfpid].save_typetree(tree)
            pos = tree.get("m_LocalPosition") or {}
            rot = self._quat_to_euler_deg(tree.get("m_LocalRotation") or {"x":0,"y":0,"z":0,"w":1})
            scale = tree.get("m_LocalScale") or {}
            vals = {"px":pos.get("x",0),"py":pos.get("y",0),"pz":pos.get("z",0),
                    "rx":rot[0],"ry":rot[1],"rz":rot[2],
                    "sx":scale.get("x",1),"sy":scale.get("y",1),"sz":scale.get("z",1)}
            for key, value in vals.items():
                self._tf_vars[key].set("%.9g" % float(value))
            self.app._set_dirty(True)
            self.app._after_edit(tfpid, tree)
            if extra is not None and extra["epoch"] == self._epoch and self.geo is not None:
                self._acc = extra["acc"]
                self._owner_pose = extra["pose"]
                self._live = {"A": np.eye(3), "d": np.zeros(3)}
                self.redraw()
            else:
                self._gl_dirty = True
                self.refresh()
            self.note.set("Ctrl+Z: perubahan Transform terakhir dibatalkan.")
        except Exception as exc:
            self.note.set("Undo gagal: " + str(exc)[:120])
        return "break"

    def _scene_root_for(self, go):
        """Find top GameObject ancestor for the selected hierarchy item."""
        app = self.app
        if go is None:
            return None
        if not app.hier_ready:
            app.build_hierarchy()
        parent = {}
        for pg, kids in app.go_children.items():
            for child in kids:
                parent[child] = pg
        seen = set()
        while go in parent and go not in seen:
            seen.add(go)
            go = parent[go]
        return go

    def _descendants_including(self, go):
        app = self.app
        found, stack = set(), [go] if go is not None else []
        while stack:
            g = stack.pop()
            if g in found:
                continue
            found.add(g)
            stack.extend(app.go_children.get(g, []))
        return found

    def invalidate(self):
        """Dipanggil App saat ada edit: buang cache scene supaya preview dibangun ulang."""
        self._scene_cache.clear()

    def refresh(self):
        self.dirty = False
        app = self.app
        pid = app.cur_pid if app.cur_pid in app.all_objs else self.pid
        if pid not in app.all_objs:   # pindah tab file / belum ada yang tampil: pakai baris terpilih
            try:
                sel = app.atree.selection()
                pid = int(sel[0]) if sel else None
            except Exception:
                pid = None
        self.pid = pid
        self._job += 1                # batalkan pemuatan sebelumnya yang masih jalan
        self.geo, self.textures = None, []
        self._owner_pose, self._sel_pts, self._hover, self._gz_msg = None, None, None, ""
        self._gizmo_drag = None
        self._live = {"A": np.eye(3), "d": np.zeros(3)}
        self._acc = (np.eye(3), np.zeros(3))
        self._epoch += 1
        self.missing, self.errors, self._tt = set(), [], {}
        self.missing_mesh, self.mesh_comps = set(), 0
        self._base_info = "Tidak ada mesh/texture untuk dipreview."
        job = dict(pid=pid, parts=[], walk_root=None, active=None)
        try:
            o = app.all_objs.get(pid)
            if o is None:
                self._base_info = "Pilih GameObject, Mesh atau Texture2D."
            else:
                tn = o.type.name
                here = (app.all_objs, pid)
                owner = app._go_owner_of(pid)
                self._selected_go = owner
                self._preview_root = self._scene_root_for(owner) if owner is not None else None
                # Hierarchy preview: show the whole root assembly. The selected GameObject
                # and its descendants stay full-bright; other meshes are ghosted references.
                self._scene_mode = owner is not None and tn not in ("Mesh", "Texture2D", "Material")
                if tn == "Texture2D":
                    self.textures = [(self._asset_name(here), here)]
                elif tn == "Mesh":
                    job["parts"] = [dict(mesh=here, M=np.eye(3), t=np.zeros(3),
                                         mats=self._mats_for_mesh(here), selected=True)]
                elif tn == "Material":
                    for sl in tex_slots(app.tt(pid)):
                        self._add_tex(self._resolve(app.all_objs, sl[1], pid), sl[0])
                elif owner is not None:
                    job["walk_root"] = self._preview_root if self._scene_mode else owner
                    job["active"] = self._descendants_including(owner)
        except Exception as e:
            self.geo, self.textures = None, []
            self._base_info = "Preview gagal: %s" % str(e)[:150]
        # Pemuatan berat (baca hierarki, export mesh, decode texture) dijalankan bertahap
        # lewat after() supaya jendela tidak "Not Responding" dan bisa dibatalkan.
        tok = self._job
        self._pump(tok, self._job_gen(tok, job))

    def _pump(self, tok, gen):
        """Jalankan generator job per potongan ~30 ms, lalu kembalikan kontrol ke Tk."""
        if tok != self._job:
            gen.close()
            return
        import time
        t0 = time.perf_counter()
        msg = None
        try:
            while True:
                m = next(gen)
                if m:
                    msg = m
                if time.perf_counter() - t0 > 0.03:
                    break
        except StopIteration:
            return
        self.config(cursor="watch")
        txt = msg or "Memuat preview..."
        self.info.set(txt)
        c = self.c3
        c.delete("all")
        c.create_text(max(c.winfo_width() // 2, 10), max(c.winfo_height() // 2, 10),
                      fill="#bbbbbb", text="Memuat preview...\n" + txt, justify="center")
        self.after(1, lambda: self._pump(tok, gen))

    def _walk_gen(self, owner, parts, poses):
        """Telusuri hierarki dari `owner` (iteratif, yield tiap GameObject)."""
        app = self.app
        if not app.hier_ready:
            app.build_hierarchy()
        objs = app.all_objs
        stack = [(owner, np.eye(3), np.zeros(3), 0)]
        while stack:
            g, M, t, depth = stack.pop()
            if depth > 12 or len(parts) > 300:
                continue
            M2, t2 = M, t
            try:
                mesh, mats, tfp = self._go_mesh_mats(objs, g)
            except Exception as e:
                mesh, mats, tfp = None, [], None
                self.errors.append("GameObject #%s dilewati: %s" % (g, str(e)[:65]))
            if tfp is not None:
                try:
                    tr = app.tt(tfp)
                    lp, lr, ls = (tr.get("m_LocalPosition"), tr.get("m_LocalRotation"),
                                  tr.get("m_LocalScale"))
                    R = quat_mat(lr["x"], lr["y"], lr["z"], lr["w"])
                    S = np.diag([ls["x"], ls["y"], ls["z"]])
                    M2 = M @ R @ S
                    t2 = t + M @ np.array([lp["x"], lp["y"], lp["z"]])
                except Exception:
                    pass
            poses[g] = dict(P=np.array(M, dtype=float), Mw=np.array(M2, dtype=float),
                            pos=np.array(t2, dtype=float))
            if mesh:
                parts.append(dict(mesh=mesh, M=M2, t=t2, mats=mats, owner=g))
            for c in reversed(app.go_children.get(g, [])):
                stack.append((c, M2, t2, depth + 1))
            yield

    def _warm_mat(self, mat):
        """Decode texture utama sebuah material ke cache (tanpa membangun geometri)."""
        objs, ptr, src_pid = mat
        ref = self._resolve(objs, ptr, src_pid)
        if ref is None:
            return
        s = pick_slot(tex_slots(self._tree(ref)))
        if s is None:
            return
        tref = self._resolve(ref[0], s[1], ref[1])
        if tref is not None and tref[0][tref[1]].type.name == "Texture2D":
            self._tex_array(tref)

    def _build_geo_safe(self, parts):
        geo = None
        try:
            geo = self._build_geo(parts)
        except Exception as geo_error:
            self.errors.append("preview material/texture path gagal: %s" % str(geo_error)[:90])
        if geo is None:
            geometry_only = [dict(p, mats=[]) for p in parts if p.get("mesh") is not None]
            if geometry_only:
                try:
                    geo = self._build_geo(geometry_only)
                    if geo is not None:
                        self.errors.append("Texture/material dilewati; mesh ditampilkan dengan warna default.")
                except Exception as fallback_error:
                    self.errors.append("fallback geometri gagal: %s" % str(fallback_error)[:90])
        return geo

    def _job_gen(self, tok, job):
        app = self.app
        try:
            parts, entry = job["parts"], None
            wr = job["walk_root"]
            if wr is not None:
                ck = (id(app.all_objs), wr)
                entry = self._scene_cache.get(ck)
                if entry is not None and entry["objs"] is not app.all_objs:
                    entry = None
                if entry is None:
                    wparts, poses = [], {}
                    for _ in self._walk_gen(wr, wparts, poses):
                        yield "Membaca hierarki... (%d mesh)" % len(wparts)
                    entry = dict(objs=app.all_objs, parts=wparts, poses=poses,
                                 geo=None, textures=[])
                    self._scene_cache[ck] = entry
                    while len(self._scene_cache) > 3:
                        self._scene_cache.pop(next(iter(self._scene_cache)))
                parts = entry["parts"]
                pose = entry["poses"].get(self._selected_go)
                if pose is not None:
                    self._owner_pose = {k: np.array(v, dtype=float) for k, v in pose.items()}
            if entry is not None and entry["geo"] is not None:
                # cache kena: cukup tandai ulang segitiga mana yang terpilih
                base = entry["geo"]
                self.textures = list(entry["textures"])
                self.geo = dict(base, base=base,
                                selected=np.isin(base["owner"],
                                                 np.fromiter(job["active"], dtype=np.int64)))
            elif parts:
                seen_m, seen_t = set(), set()
                n = len(parts)
                for i, part in enumerate(parts):
                    ref = part.get("mesh")
                    if ref is not None and self._key(ref) not in self._mesh_cache:
                        try:
                            self._mesh(ref)
                        except Exception:
                            pass            # dilaporkan oleh _build_geo
                    yield "Memuat mesh %d/%d" % (i + 1, n)
                    for mat in part.get("mats") or []:
                        mk = (id(mat[0]), mat[1].get("m_PathID"), mat[1].get("m_FileID"))
                        if mk in seen_m:
                            continue
                        seen_m.add(mk)
                        try:
                            self._warm_mat(mat)
                        except Exception:
                            pass
                        yield "Memuat texture... (mesh %d/%d)" % (i + 1, n)
                yield "Membangun geometri..."
                self.geo = self._build_geo_safe(parts)
                if entry is not None and self.geo is not None:
                    base = self.geo                      # semua segitiga terpilih = dasar cache
                    entry["geo"], entry["textures"] = base, list(self.textures)
                    self.geo = dict(base, base=base,
                                    selected=np.isin(base["owner"],
                                                     np.fromiter(job["active"], dtype=np.int64)))
        except Exception as e:
            self.geo = None
            self._base_info = "Preview gagal: %s" % str(e)[:150]
        finally:
            if tok == self._job:
                self._finish_refresh(job)

    def _finish_refresh(self, job):
        app, pid = self.app, job["pid"]
        self.config(cursor="")
        self._geo_transform_base = None
        if self.geo is not None:
            self._base_info = "%d segitiga, %d texture" % (len(self.geo["tri"]),
                                                           len(self.geo["tex"]))
            self._gl_dirty = True
        elif self.textures:
            self._base_info = "Texture2D"
        # Texture/mesh yang belum dimuat (dependency belum terbuka) diabaikan diam-diam:
        # bagian yang ada tetap digambar, sisanya pakai warna default.
        notes = []
        if self.geo is None and self.textures == []:
            if self.mesh_comps == 0 and pid in app.all_objs and \
                    app.all_objs[pid].type.name not in ("Mesh", "Texture2D", "Material"):
                notes.append("GameObject ini dan anak-anaknya tidak punya MeshFilter/"
                             "SkinnedMeshRenderer. Coba klik GameObject lain.")
        self.note.set("\n".join(notes))
        self._load_transform_ui()
        if not self._scene_mode:
            self._apply_root_transform_to_geo()
        self.btn_dep.pack_forget()
        self._no_tex = "Objek ini tidak punya texture yang bisa ditampilkan."
        self.cmb["values"] = [t[0] for t in self.textures]
        if self.textures:
            self.cmb.current(0)
        self.nb.select(self.tf if (self.geo is None and self.textures) else self.c3)
        self.redraw()
        self.show_texture()
        self.after(80, self.draw_tex)   # tab baru tampil: ukuran canvas baru valid

    # ------------------------------------------------------------- 3D
    def _ensure_gl(self):
        if moderngl is None or self._gl_failed:
            return False
        try:
            if self.gl is None:
                self.gl = GLView()
            if self._gl_dirty:
                g = self.geo
                if self.gl.base is not None and g.get("base") is self.gl.base:
                    self.gl.update_selected(g["selected"])      # cuma ganti objek terpilih
                else:
                    self.gl.set_geometry(g)
                self._gl_dirty = False
            return True
        except Exception as e:
            self._gl_failed, self._gl_err, self.gl = True, str(e)[:120], None
            return False

    def _upp(self):
        """satuan dunia per pixel layar (untuk geser)."""
        cw, ch = max(self.c3.winfo_width(), 1), max(self.c3.winfo_height(), 1)
        r = self.geo["radius"] if self.geo else 1.0
        if self._gl_mode:
            return 2 * (r * 2.8 / self.zoom) * math.tan(FOV / 2) / ch
        return 1.0 / (min(cw, ch) * 0.45 / r * self.zoom)

    # ====================================================== Gizmo ala Blender
    # Semua perhitungan interaksi dilakukan di "ruang preview" (x dicerminkan dari Unity)
    # supaya yang digerakkan persis mengikuti mouse; baru di akhir dikonversi ke nilai
    # Transform Unity (posisi lokal / quaternion / skala lokal).
    PLANE_AX = ((1, 2), (2, 0), (0, 1))   # indeks = sumbu normal bidang

    def _set_tool(self, name):
        if self._gizmo_drag is None:
            self._tool.set(name)
            self._redraw_overlay()
        return "break"

    def _set_hover(self, h):
        if h != self._hover:
            self._hover = h
            self._redraw_overlay()

    def _redraw_overlay(self):
        if self.geo is not None:
            self._draw_overlay()

    # ---- kamera: proyeksi / ray (sama persis dengan renderer GL & software) ----
    def _cam(self):
        c = self.c3
        w, h = max(c.winfo_width(), 1), max(c.winfo_height(), 1)
        r = max(float(self.geo.get("radius", 1.0)), 1e-6)
        z = max(self.zoom, 0.05)
        return dict(w=w, h=h, R=rot_matrix(self.yaw, self.pitch), gl=bool(self._gl_mode),
                    d=r * 2.8 / z, f=1.0 / math.tan(FOV / 2),
                    k=min(w, h) * 0.45 / r * self.zoom, pan=np.asarray(self.pan, dtype=float))

    @staticmethod
    def _scr(cam, P):
        """titik ruang-preview (N,3) -> (x, y, depth); x/y = NaN kalau di belakang kamera."""
        P = np.atleast_2d(np.asarray(P, dtype=float))
        v = (P - cam["pan"]) @ cam["R"].T
        depth = cam["d"] - v[:, 2]
        if cam["gl"]:
            dz = np.where(depth > 1e-6, depth, np.nan)
            s = cam["f"] * cam["h"] / 2.0
            xs = cam["w"] / 2.0 + s * v[:, 0] / dz
            ys = cam["h"] / 2.0 - s * v[:, 1] / dz
        else:
            xs = cam["w"] / 2.0 + v[:, 0] * cam["k"]
            ys = cam["h"] / 2.0 - v[:, 1] * cam["k"]
        return xs, ys, depth

    def _scr1(self, cam, P):
        xs, ys, dp = self._scr(cam, P)
        if np.isnan(xs[0]) or np.isnan(ys[0]):
            return None
        return float(xs[0]), float(ys[0]), float(dp[0])

    @staticmethod
    def _ray(cam, x, y):
        R = cam["R"]
        if cam["gl"]:
            s = cam["f"] * cam["h"] / 2.0
            dv = np.array([(x - cam["w"] / 2.0) / s, (cam["h"] / 2.0 - y) / s, -1.0])
            ro = R.T @ np.array([0.0, 0.0, cam["d"]]) + cam["pan"]
            rd = R.T @ dv
        else:
            vx, vy = (x - cam["w"] / 2.0) / cam["k"], (cam["h"] / 2.0 - y) / cam["k"]
            ro = R.T @ np.array([vx, vy, cam["d"]]) + cam["pan"]
            rd = R.T @ np.array([0.0, 0.0, -1.0])
        return ro, rd / (np.linalg.norm(rd) or 1.0)

    @staticmethod
    def _gz_unit(cam, O):
        """satuan dunia per pixel layar di posisi O (gizmo selalu berukuran tetap di layar)."""
        if cam["gl"]:
            v = cam["R"] @ (np.asarray(O, dtype=float) - cam["pan"])
            depth = max(cam["d"] - v[2], 1e-6)
            return depth / (cam["f"] * cam["h"] / 2.0)
        return 1.0 / cam["k"]

    @staticmethod
    def _line_param(O, a, ro, rd):
        """t pada garis O + t*a yang paling dekat dengan ray (a & rd unit)."""
        w0 = O - ro
        b = float(a @ rd)
        d_ = float(a @ w0)
        e_ = float(rd @ w0)
        den = 1.0 - b * b
        if den < 1e-4:          # sumbu searah pandangan: tidak bisa ditentukan
            return None
        return (b * e_ - d_) / den

    @staticmethod
    def _ray_plane(ro, rd, O, n):
        den = float(n @ rd)
        if abs(den) < 1e-5:
            return None
        return ro + (float(n @ (O - ro)) / den) * rd

    # ---- state gizmo ----
    def _gz_enabled(self):
        return (self.geo is not None and self._tf_pid is not None and
                self._owner_pose is not None)

    def _origin_L(self):
        return mx_vec(self._owner_pose["pos"]) - np.asarray(self.geo["center"], dtype=float)

    def _gz_origin(self):
        return self._origin_L() + self._live["d"]

    def _live_xform(self):
        """Transform total untuk segitiga terpilih = live (sedang ditarik) o acc (sudah commit)."""
        if self._owner_pose is None or self.geo is None:
            return None
        A2, d = self._live["A"], self._live["d"]
        A1, b1 = self._acc
        live_id = (not d.any()) and np.allclose(A2, np.eye(3))
        acc_id = (not b1.any()) and np.allclose(A1, np.eye(3))
        if live_id and acc_id:
            return None
        O = self._origin_L()
        return A2 @ A1, A2 @ (b1 - O) + O + d

    def _gz_axes(self):
        if self._tool.get() == "scale":      # skala selalu mengikuti sumbu lokal objek
            Mw = self._owner_pose["Mw"]
            out = []
            for i in range(3):
                v = Mw[:, i]
                out.append(mx_vec(v / (float(np.linalg.norm(v)) or 1.0)))
            return out
        return [np.array([-1.0, 0.0, 0.0]), np.array([0.0, 1.0, 0.0]), np.array([0.0, 0.0, 1.0])]

    def _plane_quad(self, O, axes, k, L):
        i, j = self.PLANE_AX[k]
        s0, s1 = 0.26 * L, 0.52 * L
        ai, aj = axes[i], axes[j]
        return [O + s0 * ai + s0 * aj, O + s1 * ai + s0 * aj,
                O + s1 * ai + s1 * aj, O + s0 * ai + s1 * aj]

    @staticmethod
    def _ring_pts(O, a, R, n=72):
        u, v = perp_basis(a)
        th = np.linspace(0.0, 2.0 * math.pi, n + 1)
        return O + R * (np.cos(th)[:, None] * u + np.sin(th)[:, None] * v)

    # ---- hit test ----
    def _gz_hit(self, x, y):
        if not self._gz_enabled():
            return None
        cam, O, tool = self._cam(), self._gz_origin(), self._tool.get()
        axes = self._gz_axes()
        unit = self._gz_unit(cam, O)
        p0 = self._scr1(cam, O)
        if p0 is None:
            return None
        if tool in ("move", "scale"):
            L = GZ_AX_LEN * unit
            if math.hypot(x - p0[0], y - p0[1]) <= 9:
                return ("move_view", 0) if tool == "move" else ("scale_all", 0)
            best, key = 1e9, None
            for i in range(3):
                pt = self._scr1(cam, O + axes[i] * L)
                if pt is None or math.hypot(pt[0] - p0[0], pt[1] - p0[1]) < 14:
                    continue
                d = seg_dist(x, y, p0[0], p0[1], pt[0], pt[1])
                if tool == "scale":
                    d = min(d, math.hypot(x - pt[0], y - pt[1]) - 4)
                if d <= 7 and d < best:
                    best = d
                    key = ("move_axis" if tool == "move" else "scale_axis", i)
            if key:
                return key
            if tool == "move":
                for k in range(3):
                    xs, ys, _ = self._scr(cam, self._plane_quad(O, axes, k, L))
                    if np.isnan(xs).any() or np.isnan(ys).any():
                        continue
                    if in_quad(x, y, list(zip(xs.tolist(), ys.tolist()))):
                        return ("move_plane", k)
            return None
        # rotate: hanya setengah ring yang menghadap kamera yang bisa diambil
        best, key = 1e9, None
        for i in range(3):
            xs, ys, dep = self._scr(cam, self._ring_pts(O, axes[i], GZ_RING_R * unit))
            ax_, ay_, bx_, by_ = xs[:-1], ys[:-1], xs[1:], ys[1:]
            front = (dep[:-1] <= p0[2]) & (dep[1:] <= p0[2])
            dx, dy = bx_ - ax_, by_ - ay_
            l2 = dx * dx + dy * dy + 1e-9
            t = np.clip(((x - ax_) * dx + (y - ay_) * dy) / l2, 0.0, 1.0)
            dist = np.hypot(x - (ax_ + t * dx), y - (ay_ + t * dy))
            dist = np.where(front & ~np.isnan(dist), dist, 1e9)
            m = float(dist.min())
            if m <= 7 and m < best:
                best, key = m, ("rot", i)
        return key

    def _gizmo_hover(self, e):
        if self._gizmo_drag is None and self._gz_enabled():
            self._set_hover(self._gz_hit(e.x, e.y))

    # ---- menggambar ----
    def _draw_overlay(self):
        c = self.c3
        c.delete("ov")
        if self.geo is None:
            return
        cam = self._cam()
        self._draw_selection_box(c, cam)
        if self._gz_enabled():
            self._draw_gizmo_items(c, cam)

    def _selection_outline(self, cam):
        """Outline siluet luar objek terpilih -> PhotoImage (atau None). Di-cache."""
        geo = self.geo
        xf = self._live_xform()
        key = (id(geo), self._epoch, cam["w"], cam["h"], round(self.yaw, 5), round(self.pitch, 5),
               round(self.zoom, 5), tuple(np.round(self.pan, 5)), cam["gl"],
               None if xf is None else (xf[0].tobytes(), xf[1].tobytes()))
        if key == getattr(self, "_ol_key", None):
            return self._ol_img
        self._ol_key, self._ol_img = key, None
        sel = np.flatnonzero(np.asarray(geo["selected"], dtype=bool))
        if not len(sel):
            return None
        if len(sel) > 400000:
            sel = sel[::int(math.ceil(len(sel) / 400000.0))]
        from PIL import ImageChops, ImageFilter
        P = geo["tri"][sel] - np.asarray(geo["center"], dtype=float)
        if xf is not None:
            P = P @ xf[0].T + xf[1]
        xs, ys, _ = self._scr(cam, P.reshape(-1, 3))
        xs, ys = xs.reshape(-1, 3), ys.reshape(-1, 3)
        ok = ~(np.isnan(xs).any(axis=1) | np.isnan(ys).any(axis=1))
        if not ok.any():
            return None
        # 1) mask resolusi rendah (maks ~320 px): titik sampel tiap segitiga (vektor, cepat)
        cw, ch = cam["w"], cam["h"]
        s = min(1.0, 320.0 / max(cw, ch))
        w, h = max(int(cw * s) + 1, 2), max(int(ch * s) + 1, 2)
        X = np.clip(xs[ok] * s, -1e4, 1e4)
        Y = np.clip(ys[ok] * s, -1e4, 1e4)
        px = np.concatenate([X, X.mean(1, keepdims=True), (X + np.roll(X, -1, axis=1)) / 2], axis=1).ravel()
        py = np.concatenate([Y, Y.mean(1, keepdims=True), (Y + np.roll(Y, -1, axis=1)) / 2], axis=1).ravel()
        ix, iy = px.astype(np.int32), py.astype(np.int32)
        v = (ix >= 0) & (ix < w) & (iy >= 0) & (iy < h)
        m = np.zeros((h, w), dtype=np.uint8)
        m[iy[v], ix[v]] = 255
        mimg = Image.fromarray(m)
        # segitiga besar (jarang) digambar utuh supaya tidak bolong
        ext = np.maximum(X.max(1) - X.min(1), Y.max(1) - Y.min(1))
        big = np.flatnonzero(ext > 2.5)
        if len(big) > 4000:
            big = big[np.argsort(-ext[big])[:4000]]
        if len(big):
            dr = ImageDraw.Draw(mimg)
            for i in big.tolist():
                dr.polygon([(X[i, 0], Y[i, 0]), (X[i, 1], Y[i, 1]), (X[i, 2], Y[i, 2])], fill=255)
        # 2) closing: tutup retakan antar segitiga
        mimg = mimg.filter(ImageFilter.MaxFilter(5)).filter(ImageFilter.MinFilter(5))
        # 3) isi lubang di dalam (jendela dll): piksel dalam = ada mask di 4 arah
        a = np.asarray(mimg) > 127
        filled = (np.maximum.accumulate(a, axis=1) &
                  np.maximum.accumulate(a[:, ::-1], axis=1)[:, ::-1] &
                  np.maximum.accumulate(a, axis=0) &
                  np.maximum.accumulate(a[::-1], axis=0)[::-1])
        if not filled.any():
            return None
        # 4) naikkan ke resolusi penuh, ambil tepi luar saja (tebal ~2 px)
        full = Image.fromarray(filled.astype(np.uint8) * 255).resize((cw, ch), Image.BILINEAR)
        full = full.point([0] * 128 + [255] * 128)
        ring = ImageChops.subtract(full.filter(ImageFilter.MaxFilter(5)), full)
        if ring.getbbox() is None:
            return None
        ol = Image.new("RGBA", (cw, ch), (255, 160, 40, 255))   # GZ_ORANGE
        ol.putalpha(ring)
        self._ol_img = ImageTk.PhotoImage(ol)
        return self._ol_img

    def _draw_selection_box(self, c, cam):
        """Outline siluet objek terpilih (gaya Blender)."""
        if self.geo is None or "selected" not in self.geo:
            return
        if self._gl_mode and self.gl is not None and getattr(self.gl, "outline_ok", False):
            return          # outline sudah digambar GPU (resolusi penuh, anti-alias)
        try:
            img = self._selection_outline(cam)
        except Exception:
            img = None
        if img is not None:
            c.create_image(0, 0, anchor="nw", image=img, tags=("ov",))

    def _draw_gizmo_items(self, c, cam):
        O = self._gz_origin()
        p0 = self._scr1(cam, O)
        if p0 is None:
            return
        tool = self._tool.get()
        axes = self._gz_axes()
        unit = self._gz_unit(cam, O)
        L = GZ_AX_LEN * unit
        drag = self._gizmo_drag
        active = drag["key"] if drag else None

        def shown(kind, i):
            return active is None or active == (kind, i)

        def hot(kind, i):
            return active == (kind, i) or (active is None and self._hover == (kind, i))

        if tool == "move":
            for k in range(3):
                if not shown("move_plane", k):
                    continue
                xs, ys, _ = self._scr(cam, self._plane_quad(O, axes, k, L))
                if np.isnan(xs).any() or np.isnan(ys).any():
                    continue
                flat = [v for pr in zip(xs.tolist(), ys.tolist()) for v in pr]
                h = hot("move_plane", k)
                c.create_polygon(*flat, fill=GZ_COL[k] if h else GZ_DIM[k],
                                 outline=GZ_HI[k] if h else GZ_COL[k], width=1, tags=("ov",))
            for i in range(3):
                if not shown("move_axis", i):
                    continue
                pe = self._scr1(cam, O + axes[i] * L)
                pb = self._scr1(cam, O + axes[i] * L * 0.78)
                if pe is None or pb is None:
                    continue
                ln = math.hypot(pe[0] - p0[0], pe[1] - p0[1])
                if ln < 14:        # sumbu searah pandangan: disembunyikan seperti Blender
                    continue
                ux, uy = (pe[0] - p0[0]) / ln, (pe[1] - p0[1]) / ln
                qx, qy = -uy, ux
                col = GZ_HI[i] if hot("move_axis", i) else GZ_COL[i]
                c.create_line(p0[0], p0[1], pb[0], pb[1], fill=col, width=3, tags=("ov",))
                c.create_polygon(pe[0], pe[1], pb[0] + qx * 6, pb[1] + qy * 6,
                                 pb[0] - qx * 6, pb[1] - qy * 6, fill=col, outline=col,
                                 tags=("ov",))
            if active is None and hot("move_view", 0):
                c.create_oval(p0[0] - 10, p0[1] - 10, p0[0] + 10, p0[1] + 10,
                              outline="#ffffff", width=2, tags=("ov",))
        elif tool == "scale":
            for i in range(3):
                if not shown("scale_axis", i):
                    continue
                pe = self._scr1(cam, O + axes[i] * L)
                if pe is None or math.hypot(pe[0] - p0[0], pe[1] - p0[1]) < 14:
                    continue
                col = GZ_HI[i] if hot("scale_axis", i) else GZ_COL[i]
                c.create_line(p0[0], p0[1], pe[0], pe[1], fill=col, width=3, tags=("ov",))
                c.create_rectangle(pe[0] - 6, pe[1] - 6, pe[0] + 6, pe[1] + 6, fill=col,
                                   outline=col, tags=("ov",))
            if shown("scale_all", 0):
                col = "#ffffff" if hot("scale_all", 0) else "#c8c8c8"
                c.create_rectangle(p0[0] - 8, p0[1] - 8, p0[0] + 8, p0[1] + 8, outline=col,
                                   width=2, tags=("ov",))
        else:  # rotate
            RR = GZ_RING_R * unit
            for i in range(3):
                if not shown("rot", i):
                    continue
                xs, ys, dep = self._scr(cam, self._ring_pts(O, axes[i], RR))
                h = hot("rot", i)
                for s in range(len(xs) - 1):
                    if np.isnan(xs[s]) or np.isnan(xs[s + 1]):
                        continue
                    front = dep[s] <= p0[2] and dep[s + 1] <= p0[2]
                    col = (GZ_HI[i] if h else GZ_COL[i]) if front else GZ_DIM[i]
                    c.create_line(xs[s], ys[s], xs[s + 1], ys[s + 1], fill=col,
                                  width=3 if front else 1, tags=("ov",))
        # titik origin (oranye, seperti Blender)
        c.create_oval(p0[0] - 4, p0[1] - 4, p0[0] + 4, p0[1] + 4, fill=GZ_ORANGE,
                      outline="#ffd9a0", tags=("ov",))
        if drag and self._gz_msg:
            c.create_text(drag["mx"] + 16, drag["my"] - 16, text=self._gz_msg, anchor="w",
                          fill="#ffffff", font=("Segoe UI", 10, "bold"), tags=("ov",))

    # ---- drag ----
    def _gizmo_press(self, e):
        self.c3.focus_set()
        if self._gizmo_drag is not None:
            return
        self._click = (e.x, e.y)          # kandidat klik-pilih (batal kalau kena gizmo / digeser)
        if not self._gz_enabled():
            return
        hit = self._gz_hit(e.x, e.y)
        if hit is None:
            return
        self._click = None                # kena gizmo -> bukan klik-pilih
        cam, O, axes = self._cam(), self._origin_L(), self._gz_axes()
        kind, i = hit
        p0 = self._scr1(cam, O)
        if p0 is None:
            return
        try:
            tr = self.app.tt(self._tf_pid)
            pos0 = np.array([float(tr["m_LocalPosition"][k]) for k in "xyz"])
            q0 = {k: float(tr["m_LocalRotation"][k]) for k in "xyzw"}
            s0 = np.array([float(tr["m_LocalScale"][k]) for k in "xyz"])
        except Exception:
            return
        pose = self._owner_pose
        try:
            Pinv = np.linalg.inv(pose["P"])
        except Exception:
            Pinv = np.eye(3)
        try:
            U, _S, Vt = np.linalg.svd(pose["P"])
            Rp = U @ np.diag([1.0, 1.0, np.linalg.det(U @ Vt)]) @ Vt
        except Exception:
            Rp = np.eye(3)
        ro, rd = self._ray(cam, e.x, e.y)
        g = dict(key=hit, kind=kind, i=i, cam=cam, O=O, axes=axes, p0=p0, pos0=pos0, q0=q0,
                 s0=s0, Pinv=Pinv, Rp=Rp, mx=e.x, my=e.y)
        if kind in ("move_axis", "scale_axis"):
            t0 = self._line_param(O, axes[i], ro, rd)
            if t0 is None or (kind == "scale_axis" and abs(t0) < 1e-9):
                return
            g["t0"] = t0
        elif kind in ("move_plane", "move_view"):
            n = axes[i] if kind == "move_plane" else self._ray(cam, p0[0], p0[1])[1]
            h0 = self._ray_plane(ro, rd, O, n)
            if h0 is None:
                return
            g["n"], g["h0"] = n, h0
        elif kind == "rot":
            n = axes[i]
            g["n"] = n
            g["use_plane"] = abs(float(n @ rd)) >= 0.15
            g["flip"] = 1.0 if float(n @ (-rd)) > 0 else -1.0
            if g["use_plane"]:
                h0 = self._ray_plane(ro, rd, O, n)
                if h0 is None:
                    return
                g["v0"] = h0 - O
            else:
                g["a0"] = math.atan2(e.y - p0[1], e.x - p0[0])
            g["last"], g["acc"] = 0.0, 0.0
        elif kind == "scale_all":
            g["r0"] = max(math.hypot(e.x - p0[0], e.y - p0[1]), 12.0)
        self._gizmo_drag = g
        self._hover = None
        return "break"

    def _gz_set_fields(self, **vals):
        for k, v in vals.items():
            self._tf_vars[k].set("%.9g" % float(v))

    def _gizmo_motion(self, e):
        g = self._gizmo_drag
        if g is None:
            return
        cam, O, axes = g["cam"], g["O"], g["axes"]
        kind, i = g["kind"], g["i"]
        snap = bool(e.state & 0x4)          # Ctrl = snap
        ro, rd = self._ray(cam, e.x, e.y)
        A, d, msg = np.eye(3), np.zeros(3), ""
        g["mx"], g["my"] = e.x, e.y
        pos0, s0 = g["pos0"], g["s0"]

        if kind in ("move_axis", "move_plane", "move_view"):
            if kind == "move_axis":
                t = self._line_param(O, axes[i], ro, rd)
                if t is None:
                    return "break"
                amt = t - g["t0"]
                if snap:
                    amt = round(amt / 0.1) * 0.1
                d = axes[i] * amt
            else:
                h = self._ray_plane(ro, rd, O, g["n"])
                if h is None:
                    return "break"
                d = h - g["h0"]
                if snap:
                    d = np.round(d / 0.1) * 0.1
            dl = g["Pinv"] @ mx_vec(d)               # delta dunia (Unity) -> posisi lokal
            np_ = pos0 + dl
            self._gz_set_fields(px=np_[0], py=np_[1], pz=np_[2])
            du = mx_vec(d)
            msg = "D  %+.3f  %+.3f  %+.3f" % (du[0], du[1], du[2])
        elif kind == "rot":
            n = g["n"]
            if g["use_plane"]:
                h = self._ray_plane(ro, rd, O, n)
                if h is None:
                    return "break"
                v1 = h - O
                ang = math.atan2(float(n @ np.cross(g["v0"], v1)), float(g["v0"] @ v1))
            else:
                ang = -(math.atan2(e.y - g["p0"][1], e.x - g["p0"][0]) - g["a0"]) * g["flip"]
            dd = (ang - g["last"] + math.pi) % (2 * math.pi) - math.pi   # lanjutkan lewat +-180
            g["acc"] += dd
            g["last"] = ang
            acc = g["acc"]
            if snap:
                acc = round(math.degrees(acc) / 5.0) * 5.0 * math.pi / 180.0
            A = axis_angle_mat(n, acc)
            Au = mx_mat(A)
            Rp = g["Rp"]
            Rl1 = Rp.T @ Au @ Rp @ quat_mat(g["q0"]["x"], g["q0"]["y"], g["q0"]["z"], g["q0"]["w"])
            eu = self._quat_to_euler_deg(mat_quat(Rl1))
            self._gz_set_fields(rx=eu[0], ry=eu[1], rz=eu[2])
            msg = "Rotasi  %+.1f°" % math.degrees(acc)
        else:  # scale_axis / scale_all
            if kind == "scale_axis":
                t = self._line_param(O, axes[i], ro, rd)
                if t is None:
                    return "break"
                f = t / g["t0"]
            else:
                f = math.hypot(e.x - g["p0"][0], e.y - g["p0"][1]) / g["r0"]
            if snap:
                f = round(f / 0.1) * 0.1
            if abs(f) < 1e-4:
                f = 1e-4
            fs = np.ones(3)
            if kind == "scale_all":
                fs[:] = f
            else:
                fs[i] = f
            A = np.eye(3)
            for k in range(3):
                A = A + (fs[k] - 1.0) * np.outer(axes[k], axes[k])
            ns = s0 * fs
            self._gz_set_fields(sx=ns[0], sy=ns[1], sz=ns[2])
            msg = "Skala  %.3f" % f
        self._live = {"A": A, "d": d}
        self._gz_msg = msg
        self._schedule(True)
        return "break"

    def _gizmo_release(self, _e=None):
        g = self._gizmo_drag
        if g is None:
            click, self._click = self._click, None
            if click is not None and _e is not None and \
                    math.hypot(_e.x - click[0], _e.y - click[1]) <= 5:
                self._pick(_e.x, _e.y)
            return
        self._gizmo_drag = None
        self._gz_msg = ""
        A2, d = self._live["A"], self._live["d"]
        if (not d.any()) and np.allclose(A2, np.eye(3)):
            self._load_transform_ui()
            self.redraw()
            return "break"
        pose = self._owner_pose
        pre = dict(epoch=self._epoch, acc=(self._acc[0].copy(), self._acc[1].copy()),
                   pose={k: np.array(v, dtype=float) for k, v in pose.items()})
        O = self._origin_L()
        A1, b1 = self._acc
        self._apply_transform_ui(rebuild=False, extra=pre)     # tulis ke Transform Unity
        # akumulasikan ke matriks preview + geser pose gizmo; mesh TIDAK dibangun ulang
        self._acc = (A2 @ A1, A2 @ (b1 - O) + O + d)
        Au = mx_mat(A2)
        self._owner_pose = dict(P=pose["P"], Mw=Au @ pose["Mw"], pos=pose["pos"] + mx_vec(d))
        self._live = {"A": np.eye(3), "d": np.zeros(3)}
        self.redraw()
        self.note.set("Transform diperbarui. Ctrl+Z untuk undo, Save utama untuk menulis ke file.")
        return "break"

    def _pick_at(self, x, y):
        """Ray-cast dari titik layar ke semua segitiga -> path_id GameObject terdekat."""
        geo = self.geo
        if geo is None or "owner" not in geo:
            return None
        cam = self._cam()
        ro, rd = self._ray(cam, x, y)
        tri = geo["tri"] - np.asarray(geo["center"], dtype=float)
        xf = self._live_xform()                       # transform gizmo yang sudah di-commit
        if xf is not None:
            sel = np.asarray(geo["selected"], dtype=bool)
            if sel.any():
                tri = tri.copy()
                tri[sel] = tri[sel] @ xf[0].T + xf[1]
        v0 = tri[:, 0]
        e1, e2 = tri[:, 1] - v0, tri[:, 2] - v0
        pv = np.cross(rd, e2)
        det = np.einsum("ij,ij->i", e1, pv)
        ok = np.abs(det) > 1e-12
        inv = np.zeros_like(det)
        inv[ok] = 1.0 / det[ok]
        tv = ro - v0
        u = np.einsum("ij,ij->i", tv, pv) * inv
        qv = np.cross(tv, e1)
        v = (qv @ rd) * inv
        t = np.einsum("ij,ij->i", e2, qv) * inv
        hit = ok & (u >= 0) & (v >= 0) & (u + v <= 1) & (t > 0)
        if not hit.any():
            return None
        idx = np.flatnonzero(hit)
        owner = int(geo["owner"][idx[np.argmin(t[idx])]])
        return owner if owner >= 0 else None

    def _pick(self, x, y):
        if self.geo is None:
            return
        try:
            owner = self._pick_at(x, y)
        except Exception as ex:
            self.note.set("Pilih objek gagal: " + str(ex)[:100])
            return
        if owner is None:
            return                                    # klik ruang kosong: abaikan
        if owner == self._selected_go:
            return                                    # sudah terpilih
        self.app.goto_object(owner)                   # sinkron ke Hierarchy/Komponen/Field

    def _gizmo_cancel(self, _e=None):
        if self._gizmo_drag is None:
            return
        self._gizmo_drag = None
        self._gz_msg = ""
        self._live = {"A": np.eye(3), "d": np.zeros(3)}
        self._load_transform_ui()
        self.redraw()
        self.note.set("Transformasi dibatalkan.")
        return "break"

    def redraw(self, fast=False):
        c = self.c3
        c.delete("all")
        cw, ch = c.winfo_width(), c.winfo_height()
        if cw < 20 or ch < 20:
            return
        if self.geo is None:
            c.create_text(cw // 2, ch // 2, fill="#999999", text="(tidak ada mesh)")
            return
        img = None
        if self._ensure_gl():
            try:
                img = self.gl.render(cw, ch, self.yaw, self.pitch, self.zoom, self.pan,
                                     self._live_xform())
                self._gl_mode = True
            except Exception as e:
                self._gl_failed, self._gl_err, self.gl = True, str(e)[:120], None
        if img is None:
            self._gl_mode = False
            s = 0.4 if fast else min(1.0, 520.0 / max(cw, ch))
            w, h = max(int(cw * s), 16), max(int(ch * s), 16)
            img = soft_render(self.geo, w, h, 12000 if fast else 60000, fast,
                              self.yaw, self.pitch, self.zoom, self.pan,
                              xform=self._live_xform())
            if (w, h) != (cw, ch):
                img = img.resize((cw, ch), Image.NEAREST if fast else Image.BILINEAR)
        self._photo3 = ImageTk.PhotoImage(img)
        c.create_image(0, 0, anchor="nw", image=self._photo3)
        self._draw_overlay()
        mode = "GPU" if self._gl_mode else "software"
        extra = ""
        if not self._gl_mode:
            extra = " (pip install moderngl untuk GPU)" if moderngl is None else \
                " (GPU gagal: %s)" % self._gl_err
        self.info.set("%s  [%s %s]%s" % (self._base_info, VERSION, mode, extra))

    def _schedule(self, fast):
        self._want_fast = fast
        if self._pend is None:
            self._pend = self.after_idle(self._do_redraw)

    def _do_redraw(self):
        self._pend = None
        self.redraw(self._want_fast)

    def _fly_start(self, e):
        """Aktifkan navigasi orang-pertama saat tombol kanan ditahan."""
        if self.geo is None:
            return
        self._fly_active = True
        self._fly_keys.clear()
        self._fly_last = None
        self._fly_mouse = (e.x_root, e.y_root)
        self._drag = None
        self.c3.focus_set()
        try:
            self.c3.configure(cursor="crosshair")
        except Exception:
            pass
        return "break"

    def _fly_stop(self, _e=None):
        self._fly_active = False
        self._fly_keys.clear()
        self._fly_last = None
        self._fly_mouse = None
        if self._fly_after is not None:
            try:
                self.after_cancel(self._fly_after)
            except Exception:
                pass
            self._fly_after = None
        try:
            self.c3.configure(cursor="")
        except Exception:
            pass
        return "break"

    def _fly_key_down(self, e):
        if not self._fly_active:
            return
        key = e.keysym.lower()
        if key in ("w", "a", "s", "d", "q", "e", "shift_l", "shift_r"):
            self._fly_keys.add(key)
            if self._fly_after is None:
                self._fly_tick()
            return "break"

    def _fly_key_up(self, e):
        if not self._fly_active:
            return
        self._fly_keys.discard(e.keysym.lower())
        return "break"

    def _fly_mouse_motion(self, e):
        if not self._fly_active or self.geo is None:
            return
        if self._fly_mouse is None:
            self._fly_mouse = (e.x_root, e.y_root)
            return
        dx, dy = e.x_root - self._fly_mouse[0], e.y_root - self._fly_mouse[1]
        self._fly_mouse = (e.x_root, e.y_root)
        self.yaw += dx * 0.006
        self.pitch = max(-1.52, min(1.52, self.pitch + dy * 0.006))
        self._schedule(True)

    def _fly_tick(self):
        self._fly_after = None
        if not self._fly_active:
            return
        import time
        now = time.perf_counter()
        dt = min(0.05, now - self._fly_last) if self._fly_last is not None else 0.016
        self._fly_last = now
        keys = self._fly_keys
        if keys:
            # Movement is in camera-relative coordinates, similar to Unity Scene view.
            speed = self._fly_speed * (3.0 if ("shift_l" in keys or "shift_r" in keys) else 1.0)
            forward = np.array([math.sin(self.yaw), 0.0, math.cos(self.yaw)])
            right = np.array([math.cos(self.yaw), 0.0, -math.sin(self.yaw)])
            move = np.zeros(3, dtype=float)
            if "w" in keys: move += forward
            if "s" in keys: move -= forward
            if "d" in keys: move += right
            if "a" in keys: move -= right
            if "e" in keys or "space" in keys: move[1] += 1.0
            if "q" in keys or "control_l" in keys: move[1] -= 1.0
            length = np.linalg.norm(move)
            if length:
                move /= length
                # Pan is the camera target offset; translate it opposite to camera motion.
                self.pan[0] -= move[0] * speed * dt
                self.pan[1] -= move[1] * speed * dt
                self.zoom = max(0.05, min(50.0, self.zoom + move[2] * speed * dt * 0.1))
                self._schedule(True)

    def _press(self, e, mode):
        self._drag = (e.x, e.y, mode)

    def _release(self, e):
        self._drag = None
        if not self._gl_mode:
            self.redraw()

    def _motion(self, e):
        if self._drag is None or self.geo is None:
            return
        x, y, _mode = self._drag
        dx, dy = e.x - x, e.y - y
        # Read Shift on every motion, so it can be pressed/released mid-drag.
        mode = "pan" if (e.state & 0x0001) else "orbit"
        self._drag = (e.x, e.y, mode)
        if mode == "orbit":
            self.yaw += dx * 0.01
            self.pitch = max(-1.5, min(1.5, self.pitch + dy * 0.01))
        else:
            # Geser pivot di bidang kamera. Simpan sebagai koordinat world/model,
            # agar rotasi berikutnya tetap mengorbit titik yang baru ini.
            u = self._upp()
            R = rot_matrix(self.yaw, self.pitch)
            screen_delta = np.array([-dx * u, dy * u, 0.0], dtype=float)
            self.pan += R.T @ screen_delta
        self._schedule(True)

    def _on_wheel(self, d):
        self.zoom = max(0.05, min(50.0, self.zoom * (1.12 if d > 0 else 1 / 1.12)))
        self._schedule(self._gl_mode is False)
        if not self._gl_mode:
            self.after(250, self.redraw)

    def _on_cfg(self, _e=None):
        if self._cfg:
            self.after_cancel(self._cfg)
        self._cfg = self.after(120, lambda: (self.redraw(), self.draw_tex()))

    # ------------------------------------------------------------- Texture2D
    def show_texture(self):
        i = self.cmb.current()
        self.timg_src = self.timg = None
        self.tz, self.tpan = None, [0.0, 0.0]
        self.tex_text = "" if self.textures else getattr(self, "_no_tex", "")
        if self.textures and i >= 0:
            ref = self.textures[i][1]
            try:
                img, fmt = self._decode(ref)
                self.timg_src = img
                self.tex_text = "%dx%d  %s" % (img.width, img.height, fmt)
            except Exception as e:
                self.tex_text = "Gagal decode texture: %s\n(ASTC/ETC/DXT butuh " \
                                "pip install texture2ddecoder)" % str(e)[:200]
        self._apply_mode()

    def _apply_mode(self):
        img, m = self.timg_src, self.cmode.get()
        if img is None:
            self.timg = None
        elif m == "Warna":
            self.timg = img.convert("RGB").convert("RGBA")
        elif m == "Warna + alpha":
            self.timg = img
        else:
            ch = {"Alpha": 3, "R": 0, "G": 1, "B": 2}[m]
            g = img.getchannel(ch)
            self.timg = Image.merge("RGBA", (g, g, g, Image.new("L", img.size, 255)))
        self.draw_tex()

    def draw_tex(self):
        c = self.ct
        c.delete("all")
        cw, ch = c.winfo_width(), c.winfo_height()
        if cw < 20 or ch < 20:
            return
        img = self.timg
        if img is None:
            c.create_text(cw // 2, ch // 2, fill="#cc9999" if self.textures else "#999999",
                          width=cw - 20, justify="center",
                          text=getattr(self, "tex_text", "") or "(tidak ada texture)")
            return
        iw, ih = img.size
        z = self.tz or min(cw / iw, ch / ih)
        cx, cy = iw / 2 - self.tpan[0] / z, ih / 2 - self.tpan[1] / z
        x0, y0 = cx - cw / (2 * z), cy - ch / (2 * z)
        bx0, by0 = max(0, int(x0)), max(0, int(y0))
        bx1, by1 = min(iw, math.ceil(x0 + cw / z)), min(ih, math.ceil(y0 + ch / z))
        if self._chk is None or self._chk.size != (cw, ch):
            self._chk = _checker(cw, ch)
        bg = self._chk.copy()
        if bx1 > bx0 and by1 > by0:
            reg = img.crop((bx0, by0, bx1, by1))
            dw, dh = max(1, int(reg.width * z)), max(1, int(reg.height * z))
            reg = reg.resize((dw, dh), Image.NEAREST if z >= 2 else Image.BILINEAR)
            bg.paste(reg, (int((bx0 - x0) * z), int((by0 - y0) * z)), reg)
        self._photot = ImageTk.PhotoImage(bg)
        c.create_image(0, 0, anchor="nw", image=self._photot)
        c.create_text(6, 6, anchor="nw", fill="#ffffff",
                      text="%s   %d%%" % (self.tex_text, int(z * 100)))

    def _tex_fit(self):
        self.tz, self.tpan = None, [0.0, 0.0]
        self.draw_tex()

    def _tex_wheel(self, d):
        if self.timg is None:
            return
        cw, ch = max(self.ct.winfo_width(), 1), max(self.ct.winfo_height(), 1)
        z = self.tz or min(cw / self.timg.width, ch / self.timg.height)
        self.tz = max(0.02, min(64.0, z * (1.2 if d > 0 else 1 / 1.2)))
        self.draw_tex()

    def _tex_motion(self, e):
        if self._tdrag is None or self.timg is None:
            return
        self.tpan[0] += e.x - self._tdrag[0]
        self.tpan[1] += e.y - self._tdrag[1]
        self._tdrag = (e.x, e.y)
        self.draw_tex()

if np is None:
    PreviewPanel = None


# ---- drag & drop (opsional) ------------------------------------------------
DND_MODE = None
_Base = tk.Tk
try:
    from tkinterdnd2 import TkinterDnD, DND_FILES
    _Base = TkinterDnD.Tk
    DND_MODE = "tkdnd"
except Exception:
    try:
        import windnd  # type: ignore
        DND_MODE = "windnd"
    except Exception:
        DND_MODE = None


# ======================= CORE (parser .obj + tulis Mesh) =======================
class ObjData:
    def __init__(self):
        self.positions = []
        self.normals = []
        self.uvs = []
        self.submeshes = []   # [(nama, [index...])]


def _idx(token, n):
    if token == "":
        return None
    i = int(token)
    return i - 1 if i > 0 else n + i


def parse_obj(path, scale=1.0, flip_x=True, flip_v=False):
    raw_p, raw_n, raw_t = [], [], []
    vert_map = {}
    P, N, T = [], [], []
    groups = {}
    order = []
    current = "default"

    def get_group(name):
        if name not in groups:
            groups[name] = []
            order.append(name)
        return groups[name]

    sx = -1.0 if flip_x else 1.0

    with open(path, "r", encoding="utf-8", errors="replace") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split()
            tag = parts[0]
            if tag == "v":
                raw_p.append((float(parts[1]) * scale * sx,
                              float(parts[2]) * scale,
                              float(parts[3]) * scale))
            elif tag == "vn":
                raw_n.append((float(parts[1]) * sx, float(parts[2]), float(parts[3])))
            elif tag == "vt":
                u = float(parts[1])
                v = float(parts[2]) if len(parts) > 2 else 0.0
                raw_t.append((u, 1.0 - v if flip_v else v))
            elif tag == "usemtl":
                current = " ".join(parts[1:]) or "default"
            elif tag == "f":
                corner = []
                for tok in parts[1:]:
                    s = tok.split("/")
                    vi = _idx(s[0], len(raw_p))
                    ti = _idx(s[1], len(raw_t)) if len(s) > 1 else None
                    ni = _idx(s[2], len(raw_n)) if len(s) > 2 else None
                    key = (vi, ti, ni)
                    if key not in vert_map:
                        vert_map[key] = len(P)
                        P.append(raw_p[vi])
                        T.append(raw_t[ti] if ti is not None else (0.0, 0.0))
                        N.append(raw_n[ni] if ni is not None else None)
                    corner.append(vert_map[key])
                tris = get_group(current)
                for k in range(1, len(corner) - 1):
                    a, b, c = corner[0], corner[k], corner[k + 1]
                    if flip_x:
                        b, c = c, b
                    tris.extend((a, b, c))

    if not P:
        raise ValueError("File .obj tidak punya face/vertex.")

    if any(n is None for n in N):
        acc = [[0.0, 0.0, 0.0] for _ in P]
        for _, tris in groups.items():
            for i in range(0, len(tris), 3):
                a, b, c = tris[i:i + 3]
                pa, pb, pc = P[a], P[b], P[c]
                u = (pb[0] - pa[0], pb[1] - pa[1], pb[2] - pa[2])
                v = (pc[0] - pa[0], pc[1] - pa[1], pc[2] - pa[2])
                nx = u[1] * v[2] - u[2] * v[1]
                ny = u[2] * v[0] - u[0] * v[2]
                nz = u[0] * v[1] - u[1] * v[0]
                for vi in (a, b, c):
                    acc[vi][0] -= nx
                    acc[vi][1] -= ny
                    acc[vi][2] -= nz
        for i, n in enumerate(N):
            if n is None:
                x, y, z = acc[i]
                L = math.sqrt(x * x + y * y + z * z) or 1.0
                N[i] = (x / L, y / L, z / L)

    d = ObjData()
    d.positions, d.normals, d.uvs = P, N, T
    d.submeshes = [(name, groups[name]) for name in order if groups[name]]
    return d


def _calc_normals(P, N, groups):
    acc = [[0.0, 0.0, 0.0] for _ in P]
    for tris in groups.values():
        for i in range(0, len(tris), 3):
            a, b, c = tris[i:i + 3]
            pa, pb, pc = P[a], P[b], P[c]
            u = (pb[0] - pa[0], pb[1] - pa[1], pb[2] - pa[2])
            v = (pc[0] - pa[0], pc[1] - pa[1], pc[2] - pa[2])
            nx = u[1] * v[2] - u[2] * v[1]
            ny = u[2] * v[0] - u[0] * v[2]
            nz = u[0] * v[1] - u[1] * v[0]
            for vi in (a, b, c):
                acc[vi][0] -= nx
                acc[vi][1] -= ny
                acc[vi][2] -= nz
    for i, n in enumerate(N):
        if n is None:
            x, y, z = acc[i]
            L = math.sqrt(x * x + y * y + z * z) or 1.0
            N[i] = (x / L, y / L, z / L)


_I3 = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]


def _m3_mul(a, b):
    return [[a[i][0] * b[0][j] + a[i][1] * b[1][j] + a[i][2] * b[2][j] for j in range(3)]
            for i in range(3)]


def _m3_det(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def _m3_inv_t(m):
    """Inverse-transpose (untuk transform normal). Matriks singular -> identitas."""
    d = _m3_det(m)
    if abs(d) < 1e-12:
        return [r[:] for r in _I3]
    c = [[0.0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            r = [x for x in range(3) if x != i]
            q = [x for x in range(3) if x != j]
            minor = m[r[0]][q[0]] * m[r[1]][q[1]] - m[r[0]][q[1]] * m[r[1]][q[0]]
            c[i][j] = ((-1) ** (i + j)) * minor / d
    return c


def _m3_apply(m, x, y, z):
    return (m[0][0] * x + m[0][1] * y + m[0][2] * z,
            m[1][0] * x + m[1][1] * y + m[1][2] * z,
            m[2][0] * x + m[2][1] * y + m[2][2] * z)


DAE_RESET = "Reset rotasi (selalu tegak, rotasi node dibuang)"
DAE_FOLLOW = "Ikuti rotasi node Blender (90 -> 0, 0 -> -90)"
DAE_IGNORE = "Abaikan node (cara lama)"
DAE_MODES = {DAE_RESET: "reset", DAE_FOLLOW: "follow", DAE_IGNORE: "ignore"}


def _scale_only(m):
    """Buang rotasi dari matriks 3x3, sisakan skala (panjang tiap kolom)."""
    def col(j):
        return math.sqrt(m[0][j] ** 2 + m[1][j] ** 2 + m[2][j] ** 2) or 1.0
    return [[col(0), 0.0, 0.0], [0.0, col(1), 0.0], [0.0, 0.0, col(2)]]


def parse_dae(path, scale=1.0, flip_x=True, flip_v=False, node_mode="reset"):
    """Import COLLADA (.dae): semua <geometry>, triangles/polylist/polygons,
    submesh per material. unit dihormati.

    node_mode:
      "reset"  : rotasi node dibuang, data mesh dipakai apa adanya dan dianggap sudah
                 tegak (Y-up, tanpa konversi sumbu). Rotasi objek di Blender berapa pun
                 (0, 30, 90, ...) hasilnya sama: lurus, rotasi 0 di Unity.
                 Skala node dipertahankan, posisi diabaikan.
      "follow" : rotasi + skala node ikut dipanggang lalu up_axis dikonversi, seperti Unity
                 (Blender X=90 -> tegak/0 di Unity, X=0 -> berbaring/-90).
      "ignore" : transform node diabaikan, up_axis tetap dikonversi (cara lama)."""
    import xml.etree.ElementTree as ET
    root = ET.parse(path).getroot()

    def tag(e):
        return e.tag.rsplit("}", 1)[-1]

    def kids(e, name):
        return [c for c in e if tag(c) == name]

    def first(e, name):
        k = kids(e, name)
        return k[0] if k else None

    unit, up = 1.0, "Y_UP"
    for a in root.iter():
        if tag(a) == "asset":
            u, ua = first(a, "unit"), first(a, "up_axis")
            if u is not None and u.get("meter"):
                unit = float(u.get("meter"))
            if ua is not None and ua.text:
                up = ua.text.strip()
            break
    if node_mode == "reset":
        up = "Y_UP"      # data dianggap sudah tegak, tanpa konversi sumbu
    k = scale * unit
    sx = -1.0 if flip_x else 1.0

    def tp(x, y, z, M):
        if M is not None:
            x, y, z = _m3_apply(M, x, y, z)
        if up == "Z_UP":
            y, z = z, -y
        return (x * k * sx, y * k, z * k)

    def tn(x, y, z, Mn):
        if Mn is not None:
            x, y, z = _m3_apply(Mn, x, y, z)
            L = math.sqrt(x * x + y * y + z * z) or 1.0
            x, y, z = x / L, y / L, z / L
        if up == "Z_UP":
            y, z = z, -y
        return (x * sx, y, z)

    # ---- transform node -> daftar matriks 3x3 per geometry ----
    def node_linear(node):
        L = _I3
        for c in node:
            t = tag(c)
            if not c.text:
                continue
            try:
                v = [float(x) for x in c.text.split()]
            except ValueError:
                continue
            if t == "matrix" and len(v) >= 16:
                L = _m3_mul(L, [[v[0], v[1], v[2]], [v[4], v[5], v[6]], [v[8], v[9], v[10]]])
            elif t == "rotate" and len(v) >= 4:
                ax, ay, az = v[0], v[1], v[2]
                n = math.sqrt(ax * ax + ay * ay + az * az)
                if n < 1e-12:
                    continue
                ax, ay, az = ax / n, ay / n, az / n
                th = math.radians(v[3])
                cs, sn = math.cos(th), math.sin(th)
                tt = 1.0 - cs
                R = [[tt * ax * ax + cs, tt * ax * ay - sn * az, tt * ax * az + sn * ay],
                     [tt * ax * ay + sn * az, tt * ay * ay + cs, tt * ay * az - sn * ax],
                     [tt * ax * az - sn * ay, tt * ay * az + sn * ax, tt * az * az + cs]]
                L = _m3_mul(L, R)
            elif t == "scale" and len(v) >= 3:
                L = _m3_mul(L, [[v[0], 0.0, 0.0], [0.0, v[1], 0.0], [0.0, 0.0, v[2]]])
        return L

    inst = {}   # geometry id -> [matriks 3x3, ...]
    if node_mode != "ignore":
        node_by_id = {n.get("id"): n for n in root.iter() if tag(n) == "node" and n.get("id")}
        ctrl_geom = {}
        for c in root.iter():
            if tag(c) == "controller":
                sk = first(c, "skin")
                if sk is not None and sk.get("source"):
                    ctrl_geom[c.get("id")] = sk.get("source")[1:]

        def visit(node, M, depth=0):
            if depth > 60:
                return
            M2 = _m3_mul(M, node_linear(node))
            for c in node:
                t = tag(c)
                url = (c.get("url") or "")[1:]
                if t == "instance_geometry":
                    inst.setdefault(url, []).append(M2)
                elif t == "instance_controller":
                    g = ctrl_geom.get(url)
                    if g:
                        inst.setdefault(g, []).append(M2)
                elif t == "instance_node":
                    if url in node_by_id:
                        visit(node_by_id[url], M2, depth + 1)
                elif t == "node":
                    visit(c, M2, depth + 1)

        for vs in root.iter():
            if tag(vs) == "visual_scene":
                for n in kids(vs, "node"):
                    visit(n, _I3)
        if node_mode == "reset":
            for gid, lst in inst.items():
                inst[gid] = [_scale_only(M) for M in lst]

    P, N, T = [], [], []
    vert_map = {}
    groups, order = {}, []

    for geom in root.iter():
        if tag(geom) != "geometry":
            continue
        mesh = first(geom, "mesh")
        if mesh is None:
            continue
        sources = {}
        for s in kids(mesh, "source"):
            fa = first(s, "float_array")
            if fa is None or not fa.text:
                continue
            vals = [float(x) for x in fa.text.split()]
            tc = first(s, "technique_common")
            acc = first(tc, "accessor") if tc is not None else None
            stride = int(acc.get("stride", "1")) if acc is not None else 1
            sources[s.get("id")] = (vals, stride)
        vmap = {}
        for v in kids(mesh, "vertices"):
            for inp in kids(v, "input"):
                if inp.get("semantic") == "POSITION":
                    vmap[v.get("id")] = inp.get("source")[1:]

        mats = inst.get(geom.get("id")) or [None]
        for ii, M in enumerate(mats):
            Mn = _m3_inv_t(M) if M is not None else None
            rev = flip_x != (M is not None and _m3_det(M) < 0)   # winding dibalik?

            for prim in mesh:
                pt = tag(prim)
                if pt not in ("triangles", "polylist", "polygons"):
                    continue
                inputs = kids(prim, "input")
                if not inputs:
                    continue
                stride = max(int(i.get("offset", "0")) for i in inputs) + 1
                off = {}
                for i in inputs:
                    sem = i.get("semantic")
                    if sem not in off:
                        off[sem] = (int(i.get("offset", "0")), i.get("source", "#")[1:])
                if "VERTEX" not in off:
                    continue
                posid = vmap.get(off["VERTEX"][1], off["VERTEX"][1])
                if posid not in sources:
                    continue
                pvals, pstr = sources[posid]
                nsrc = sources.get(off["NORMAL"][1]) if "NORMAL" in off else None
                tsrc = sources.get(off["TEXCOORD"][1]) if "TEXCOORD" in off else None

                def corner_vertex(c):
                    vi = c[off["VERTEX"][0]]
                    ni = c[off["NORMAL"][0]] if nsrc else None
                    ti = c[off["TEXCOORD"][0]] if tsrc else None
                    key = (ii, posid, off.get("NORMAL"), off.get("TEXCOORD"), vi, ni, ti)
                    if key not in vert_map:
                        vert_map[key] = len(P)
                        P.append(tp(pvals[vi * pstr], pvals[vi * pstr + 1],
                                    pvals[vi * pstr + 2], M))
                        if nsrc:
                            nv, ns = nsrc
                            N.append(tn(nv[ni * ns], nv[ni * ns + 1], nv[ni * ns + 2], Mn))
                        else:
                            N.append(None)
                        if tsrc:
                            tv, ts = tsrc
                            u = tv[ti * ts]
                            v = tv[ti * ts + 1] if ts > 1 else 0.0
                            T.append((u, 1.0 - v if flip_v else v))
                        else:
                            T.append((0.0, 0.0))
                    return vert_map[key]

                faces = []   # tiap face = daftar indeks vertex
                if pt == "triangles":
                    p = first(prim, "p")
                    if p is None or not p.text:
                        continue
                    arr = [int(x) for x in p.text.split()]
                    corners = [corner_vertex(arr[i:i + stride])
                               for i in range(0, len(arr) - stride + 1, stride)]
                    faces = [corners[i:i + 3] for i in range(0, len(corners) - 2, 3)]
                elif pt == "polylist":
                    p, vc = first(prim, "p"), first(prim, "vcount")
                    if p is None or vc is None or not p.text or not vc.text:
                        continue
                    arr = [int(x) for x in p.text.split()]
                    pos = 0
                    for n in (int(x) for x in vc.text.split()):
                        faces.append([corner_vertex(arr[(pos + j) * stride:(pos + j + 1) * stride])
                                      for j in range(n)])
                        pos += n
                else:   # polygons
                    for p in kids(prim, "p"):
                        if not p.text:
                            continue
                        arr = [int(x) for x in p.text.split()]
                        faces.append([corner_vertex(arr[i:i + stride])
                                      for i in range(0, len(arr) - stride + 1, stride)])

                name = prim.get("material") or "default"
                if name not in groups:
                    groups[name] = []
                    order.append(name)
                tris = groups[name]
                for f in faces:
                    for j in range(1, len(f) - 1):
                        a, b, c = f[0], f[j], f[j + 1]
                        if rev:
                            b, c = c, b
                        tris.extend((a, b, c))

    if not P or not any(groups[n] for n in order):
        raise ValueError("File .dae tidak punya geometry (triangles/polylist/polygons).")
    if any(n is None for n in N):
        _calc_normals(P, N, groups)
    d = ObjData()
    d.positions, d.normals, d.uvs = P, N, T
    d.submeshes = [(n, groups[n]) for n in order if groups[n]]
    return d


def _like(orig, data: bytes):
    if isinstance(orig, (bytes, bytearray)):
        return bytes(data)
    return list(data)


def _zero_compressed(cm):
    if not isinstance(cm, dict):
        return
    for k, v in cm.items():
        if isinstance(v, dict):
            for kk in list(v.keys()):
                if kk == "m_Data":
                    v[kk] = _like(v[kk], b"")
                elif kk in ("m_NumItems", "m_BitSize"):
                    v[kk] = 0
                elif kk in ("m_Range", "m_StartValue"):
                    v[kk] = 0.0
        elif isinstance(v, list):
            cm[k] = []
        elif isinstance(v, (int, float)):
            cm[k] = 0


def _bounds(pts):
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    zs = [p[2] for p in pts]
    mn = (min(xs), min(ys), min(zs))
    mx = (max(xs), max(ys), max(zs))
    c = {"x": (mn[0] + mx[0]) / 2, "y": (mn[1] + mx[1]) / 2, "z": (mn[2] + mx[2]) / 2}
    e = {"x": (mx[0] - mn[0]) / 2, "y": (mx[1] - mn[1]) / 2, "z": (mx[2] - mn[2]) / 2}
    return c, e


def build_mesh_tree(tree, obj: ObjData):
    vd = tree.get("m_VertexData")
    if not vd or "m_Channels" not in vd:
        raise RuntimeError(
            "Format mesh ini (Unity lama, < 2017.3) belum didukung oleh tool ini.")

    nverts = len(obj.positions)
    buf = bytearray()
    for i in range(nverts):
        px, py, pz = obj.positions[i]
        nx, ny, nz = obj.normals[i]
        u, v = obj.uvs[i]
        buf += struct.pack("<8f", px, py, pz, nx, ny, nz, u, v)

    channels = vd["m_Channels"]
    for ch in channels:
        ch["stream"] = 0
        ch["offset"] = 0
        ch["format"] = 0
        ch["dimension"] = 0
    channels[0].update(offset=0, dimension=3)
    channels[1].update(offset=12, dimension=3)
    channels[4].update(offset=24, dimension=2)

    vd["m_VertexCount"] = nverts
    vd["m_DataSize"] = _like(vd.get("m_DataSize", b""), bytes(buf))

    use32 = nverts > 65535
    fmt_char = "I" if use32 else "H"
    all_idx = bytearray()
    template = (tree.get("m_SubMeshes") or [{}])[0]
    submeshes = []
    for name, tris in obj.submeshes:
        first_byte = len(all_idx)
        all_idx += struct.pack("<%d%s" % (len(tris), fmt_char), *tris)
        used = sorted(set(tris))
        sm = dict(template)
        aabb_c, aabb_e = _bounds([obj.positions[i] for i in used])
        for k, val in (("firstByte", first_byte),
                       ("indexCount", len(tris)),
                       ("topology", 0),
                       ("triangleCount", len(tris) // 3),
                       ("baseVertex", 0),
                       ("firstVertex", used[0]),
                       ("vertexCount", used[-1] - used[0] + 1)):
            if k in sm or k in ("firstByte", "indexCount", "topology"):
                sm[k] = val
        sm["localAABB"] = {"m_Center": aabb_c, "m_Extent": aabb_e}
        submeshes.append(sm)
    while len(all_idx) % 4:
        all_idx += b"\x00"

    tree["m_SubMeshes"] = submeshes
    tree["m_IndexBuffer"] = _like(tree.get("m_IndexBuffer", b""), bytes(all_idx))
    if "m_IndexFormat" in tree:
        tree["m_IndexFormat"] = 1 if use32 else 0

    c, e = _bounds(obj.positions)
    tree["m_LocalAABB"] = {"m_Center": c, "m_Extent": e}

    for k in ("m_Skin", "m_BindPose", "m_BoneNameHashes", "m_BonesAABB"):
        if k in tree:
            tree[k] = []
    if "m_RootBoneNameHash" in tree:
        tree["m_RootBoneNameHash"] = 0
    if "m_VariableBoneCountWeights" in tree:
        vb = tree["m_VariableBoneCountWeights"]
        if isinstance(vb, dict) and "m_Data" in vb:
            vb["m_Data"] = []
    empty_shapes = {"vertices": [], "shapes": [], "channels": [], "fullWeights": []}
    if "m_Shapes" in tree:
        tree["m_Shapes"] = dict(empty_shapes)
    if "m_BlendShapeData" in tree:
        tree["m_BlendShapeData"] = dict(empty_shapes)
    if "m_MeshCompression" in tree:
        tree["m_MeshCompression"] = 0
    if "m_CompressedMesh" in tree:
        _zero_compressed(tree["m_CompressedMesh"])
    if isinstance(tree.get("m_StreamData"), dict):
        sd = tree["m_StreamData"]
        sd["path"] = ""
        sd["offset"] = 0
        sd["size"] = 0
    if "m_IsReadable" in tree:
        tree["m_IsReadable"] = True
    if "m_KeepVertices" in tree:
        tree["m_KeepVertices"] = False
    if "m_KeepIndices" in tree:
        tree["m_KeepIndices"] = False
    return tree


def load_env(path):
    return UnityPy.load(path)


# ================================ PLUGIN SYSTEM ================================
def parse_tree_bytes(o, data):
    """Parse `data` sebagai typetree dari tipe objek `o` (untuk data yang BUKAN dari file asli)."""
    from UnityPy.helpers import TypeTreeHelper
    from UnityPy.streams import EndianBinaryReader
    node = o._get_typetree_node(None)
    r = EndianBinaryReader(data, endian=o.reader.endian)
    return TypeTreeHelper.read_typetree(node, r, as_dict=True, assetsfile=o.assets_file,
                                        byte_size=len(data), check_read=True)


def read_tree(o):
    """Typetree objek sebagai dict. UnityPy read_typetree() SELALU membaca byte asli dari
    file; kalau objek sudah diubah (save_typetree / set_raw_data), data barunya ada di o.data."""
    if o.data is None:
        return o.read_typetree()
    return parse_tree_bytes(o, bytes(o.data))


def raw_bytes(o):
    """Data mentah objek, versi yang sudah diedit kalau ada."""
    return bytes(o.data) if o.data is not None else o.get_raw_data()


class UserCancel(Exception):
    """Dilempar plugin kalau pengguna membatalkan lewat dialog konfirmasi."""


class Plugin:
    """Basis plugin import/export untuk satu tipe asset Unity.

    Atribut:
        name            nama tampilan
        type_name       tipe asset UnityPy yang ditangani ("Texture2D", "Mesh", ...)
        description     keterangan singkat
        default_ext     ekstensi default saat export (".png")
        import_exts     tuple ekstensi yang bisa di-import, huruf kecil: (".png", ".jpg")
        import_filetypes / export_filetypes   untuk dialog file Tk
    """
    name = "Plugin"
    type_name = ""
    description = ""
    default_ext = ""
    import_exts = ()
    import_filetypes = []
    export_filetypes = []

    def export_asset(self, app, obj, path):
        raise NotImplementedError

    def import_asset(self, app, obj, path, interactive=True, confirm_target=False):
        """Harus mengembalikan (nama_baru_atau_None, pesan)."""
        raise NotImplementedError


ASLI = "(sama seperti asli)"


def tex_format_name(v):
    try:
        from UnityPy.enums import TextureFormat
        return TextureFormat(int(v)).name
    except Exception:
        return str(v)


def tex_format_choices():
    """Daftar format target untuk import texture (yang bisa di-encode)."""
    try:
        from UnityPy.enums import TextureFormat
        names = [f.name for f in TextureFormat]
    except Exception:
        names = []
    common = ["RGBA32", "BGRA32", "ARGB32", "RGB24", "RGBA4444", "ARGB4444", "RGB565",
              "Alpha8", "R8", "R16", "RGBA64", "RHalf", "RGHalf", "RGBAHalf",
              "DXT1", "DXT5", "BC4", "BC5", "BC6H", "BC7",
              "ETC_RGB4", "ETC2_RGB", "ETC2_RGBA1", "ETC2_RGBA8",
              "ASTC_RGB_4x4", "ASTC_RGBA_4x4", "ASTC_RGB_5x5", "ASTC_RGBA_5x5",
              "ASTC_RGB_6x6", "ASTC_RGBA_6x6", "ASTC_RGB_8x8", "ASTC_RGBA_8x8",
              "ASTC_RGB_10x10", "ASTC_RGBA_10x10", "ASTC_RGB_12x12", "ASTC_RGBA_12x12"]
    have = set(names)
    first = [n for n in common if n in have]
    rest = sorted(n for n in names if n not in set(first) and "Crunched" not in n)
    return [ASLI] + first + rest


class MeshPlugin(Plugin):
    name = "Model 3D (.obj/.dae)"
    type_name = "Mesh"
    description = "Import OBJ & COLLADA (.dae), export OBJ"
    default_ext = ".obj"
    import_exts = (".obj", ".dae")
    import_filetypes = [("Model 3D", "*.obj *.dae"), ("Wavefront OBJ", "*.obj"),
                        ("COLLADA", "*.dae")]
    export_filetypes = [("Wavefront OBJ", "*.obj")]

    def export_asset(self, app, obj, path):
        m = obj.read()
        text = m.export("obj")
        if isinstance(text, bytes):
            text = text.decode("utf-8", "replace")
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)

    def import_asset(self, app, o, path, interactive=True, confirm_target=False):
        if os.path.splitext(path)[1].lower() == ".dae":
            d = parse_dae(path, app.get_scale(), app.flip_x.get(), app.flip_v.get(),
                          DAE_MODES.get(app.dae_mode.get(), "reset"))
        else:
            d = parse_obj(path, app.get_scale(), app.flip_x.get(), app.flip_v.get())
        tree = read_tree(o)
        if interactive:
            warn = []
            if tree.get("m_Skin") or tree.get("m_BindPose"):
                warn.append("Mesh asli adalah skinned (punya bone). Hasilnya jadi statis dan "
                            "bisa rusak/hilang di game.")
            if len(d.submeshes) != len(tree.get("m_SubMeshes", [])):
                warn.append("Jumlah submesh .obj (%d) beda dengan mesh asli (%d). Slot "
                            "material bisa tidak cocok."
                            % (len(d.submeshes), len(tree.get("m_SubMeshes", []))))
            if confirm_target:
                warn.insert(0, "Import '%s' ke mesh '%s' (#%d)?"
                            % (os.path.basename(path), tree.get("m_Name", ""), o.path_id))
            if warn and not app.ask("Konfirmasi", "\n\n".join(warn) + "\n\nLanjut?"):
                raise UserCancel()
        tree = build_mesh_tree(tree, d)
        new_name = os.path.splitext(os.path.basename(path))[0] if interactive else None
        if new_name:
            tree["m_Name"] = new_name
        o.save_typetree(tree)
        return new_name, "mesh %d diganti dengan %s (%d vertex, %d submesh)" % (
            o.path_id, os.path.basename(path), len(d.positions), len(d.submeshes))


class Texture2DPlugin(Plugin):
    name = "Texture (gambar)"
    type_name = "Texture2D"
    description = "Import / export Texture2D <-> PNG/JPG/BMP/TGA/WEBP"
    default_ext = ".png"
    import_exts = (".png", ".jpg", ".jpeg", ".bmp", ".tga", ".tif", ".tiff", ".webp")
    import_filetypes = [("Gambar", "*.png *.jpg *.jpeg *.bmp *.tga *.tif *.tiff *.webp")]
    export_filetypes = [("PNG", "*.png"), ("JPEG", "*.jpg *.jpeg"),
                        ("BMP", "*.bmp"), ("TGA", "*.tga")]

    @staticmethod
    def _apply(tex, img, fmt=None, mips=1):
        if hasattr(tex, "set_image"):
            kw = {}
            if fmt is not None:
                kw["target_format"] = fmt
            if mips and mips > 1:
                kw["mipmap_count"] = mips
            try:
                tex.set_image(img, **kw)
            except TypeError:
                kw.pop("mipmap_count", None)
                tex.set_image(img, **kw)
        else:
            tex.image = img
        tex.save()

    def export_asset(self, app, obj, path):
        tex = obj.read()
        fmt_name = tex_format_name(getattr(tex, "m_TextureFormat", None))
        try:
            img = tex.image
        except Exception as e:
            raise RuntimeError("Gagal decode texture format %s: %s\n(ASTC/ETC/DXT butuh paket "
                               "texture2ddecoder; format Crunched belum tentu didukung.)"
                               % (fmt_name, e))
        if img is None:
            raise RuntimeError("Texture format %s tidak bisa didecode." % fmt_name)
        ext = os.path.splitext(path)[1].lower()
        if ext in (".jpg", ".jpeg") and img.mode not in ("RGB", "L"):
            img = img.convert("RGB")
        img.save(path)

    def import_asset(self, app, obj, path, interactive=True, confirm_target=False):
        from PIL import Image
        if confirm_target:
            try:
                nm = obj.peek_name() or ""
            except Exception:
                nm = ""
            if not app.ask("Konfirmasi", "Import '%s' ke texture '%s' (#%d)?"
                                         % (os.path.basename(path), nm, obj.path_id)):
                raise UserCancel()
        img = Image.open(path)
        img.load()
        img = img.convert("RGBA")
        from UnityPy.enums import TextureFormat
        choice = app.tex_format.get() if hasattr(app, "tex_format") else ASLI
        keep_mips = app.tex_mips.get() if hasattr(app, "tex_mips") else True
        tex = obj.read()
        mips = getattr(tex, "m_MipCount", 1) if keep_mips else 1
        old_fmt = tex_format_name(getattr(tex, "m_TextureFormat", None))
        note = ""
        if choice and not choice.startswith("("):
            fmt = getattr(TextureFormat, choice, None)
            if fmt is None:
                raise ValueError("Format tidak dikenal: %s" % choice)
            try:
                self._apply(tex, img, fmt, mips)
            except Exception as e:
                raise RuntimeError("Gagal meng-encode ke %s: %s\n\nASTC/ETC/DXT butuh paket "
                                   "astc_encoder / etcpak. Atau pilih format lain "
                                   "(Tools > Opsi import texture)." % (choice, e))
            used = choice
        else:
            try:
                self._apply(tex, img, None, mips)
                used = old_fmt
            except Exception as first_err:
                try:
                    tex = obj.read()
                    self._apply(tex, img, TextureFormat.RGBA32, mips)
                    used = "RGBA32"
                    note = " (format asli %s gagal di-encode: %s)" % (old_fmt, first_err)
                except Exception:
                    raise first_err
        return None, "texture %d diganti dengan %s (%dx%d, format %s)%s" % (
            obj.path_id, os.path.basename(path), img.width, img.height, used, note)


def plugins_dir():
    # kalau dibungkus jadi .exe (PyInstaller), cari di samping .exe, bukan folder temp
    if getattr(sys, "frozen", False):
        base = os.path.dirname(sys.executable)
    else:
        base = os.path.dirname(os.path.abspath(__file__))
    return os.path.join(base, "plugins")


def load_plugins():
    """Plugin bawaan + semua plugins/*.py (yang punya daftar PLUGINS)."""
    plugins = [Texture2DPlugin(), MeshPlugin()]
    errors = []
    d = plugins_dir()
    if os.path.isdir(d):
        for fn in sorted(os.listdir(d)):
            if not fn.endswith(".py") or fn.startswith("_"):
                continue
            full = os.path.join(d, fn)
            try:
                spec = importlib.util.spec_from_file_location(
                    "obj2mesh_plugin_" + fn[:-3], full)
                mod = importlib.util.module_from_spec(spec)
                mod.Plugin = Plugin
                mod.UserCancel = UserCancel
                spec.loader.exec_module(mod)
                for p in getattr(mod, "PLUGINS", []):
                    if isinstance(p, type):
                        p = p()
                    plugins.append(p)
            except Exception as e:
                errors.append("Plugin %s gagal dimuat: %s" % (fn, e))
    return plugins, errors


# ============================== Dialog nilai baru ==============================
class NewValueDialog(tk.Toplevel):
    TYPES = ["int", "float", "string", "bool", "PPtr (fileID,pathID)", "JSON (dict/list)"]
    HINTS = {"int": "0", "float": "0.0", "string": "", "bool": "false",
             "PPtr (fileID,pathID)": "0,0", "JSON (dict/list)": "{}"}

    def __init__(self, parent):
        super().__init__(parent)
        self.title("Tambah item array")
        self.transient(parent)
        self.resizable(False, False)
        self.result = None
        f = ttk.Frame(self, padding=12)
        f.pack(fill="both", expand=True)
        ttk.Label(f, text="Array ini kosong, jadi tipe item harus dipilih.").grid(
            row=0, column=0, columnspan=2, sticky="w", pady=(0, 8))
        ttk.Label(f, text="Tipe:").grid(row=1, column=0, sticky="w")
        self.cmb = ttk.Combobox(f, values=self.TYPES, state="readonly", width=24)
        self.cmb.current(0)
        self.cmb.grid(row=1, column=1, sticky="we", pady=2)
        ttk.Label(f, text="Nilai:").grid(row=2, column=0, sticky="w")
        self.ent = ttk.Entry(f, width=40)
        self.ent.grid(row=2, column=1, sticky="we", pady=2)
        self.ent.insert(0, "0")
        self.cmb.bind("<<ComboboxSelected>>", self._on_type)
        bf = ttk.Frame(f)
        bf.grid(row=3, column=0, columnspan=2, sticky="e", pady=(10, 0))
        ttk.Button(bf, text="OK", command=self._ok).pack(side="left")
        ttk.Button(bf, text="Batal", command=self.destroy).pack(side="left", padx=(6, 0))
        self.bind("<Return>", lambda e: self._ok())
        self.bind("<Escape>", lambda e: self.destroy())
        self.ent.focus_set()
        self.grab_set()
        self.wait_window(self)

    def _on_type(self, _e=None):
        self.ent.delete(0, "end")
        self.ent.insert(0, self.HINTS.get(self.cmb.get(), ""))

    def _ok(self):
        t, s = self.cmb.get(), self.ent.get()
        try:
            if t == "int":
                v = int(s.strip() or "0", 0)
            elif t == "float":
                v = float(s.strip().replace(",", ".") or "0")
            elif t == "string":
                v = s
            elif t == "bool":
                v = s.strip().lower() in ("1", "true", "yes", "ya")
            elif t.startswith("PPtr"):
                a, b = s.split(",")
                v = {"m_FileID": int(a), "m_PathID": int(b)}
            else:
                v = json.loads(s)
        except Exception as e:
            messagebox.showerror("Nilai salah", str(e), parent=self)
            return
        self.result = (v,)
        self.destroy()


class PathDialog(tk.Toplevel):
    """Dialog input path dependency (bisa pilih dari file yang terbuka / browse)."""

    def __init__(self, parent, title, initial="", suggestions=()):
        super().__init__(parent)
        self.title(title)
        self.transient(parent)
        self.resizable(False, False)
        self.result = None
        f = ttk.Frame(self, padding=12)
        f.pack(fill="both", expand=True)
        ttk.Label(f, text="Path dependency (nama file, atau archive:/CAB-xxx/CAB-xxx "
                          "untuk bundle):").grid(row=0, column=0, columnspan=3,
                                                 sticky="w", pady=(0, 6))
        self.var = tk.StringVar(value=initial)
        self.cmb = ttk.Combobox(f, textvariable=self.var, values=list(suggestions), width=62)
        self.cmb.grid(row=1, column=0, columnspan=2, sticky="we")
        ttk.Button(f, text="Pilih file...", command=self._browse).grid(
            row=1, column=2, padx=(6, 0))
        bf = ttk.Frame(f)
        bf.grid(row=2, column=0, columnspan=3, sticky="e", pady=(10, 0))
        ttk.Button(bf, text="OK", command=self._ok).pack(side="left")
        ttk.Button(bf, text="Batal", command=self.destroy).pack(side="left", padx=(6, 0))
        self.bind("<Return>", lambda e: self._ok())
        self.bind("<Escape>", lambda e: self.destroy())
        self.cmb.focus_set()
        self.grab_set()
        self.wait_window(self)

    def _browse(self):
        p = filedialog.askopenfilename(parent=self, title="Pilih file dependency")
        if p:
            self.var.set(os.path.basename(p))

    def _ok(self):
        s = self.var.get().strip()
        if not s:
            messagebox.showerror("Kosong", "Path tidak boleh kosong.", parent=self)
            return
        self.result = s
        self.destroy()


# ============================== GUI ==============================
# state per-file yang ditukar saat pindah tab
STATE_KEYS = ("sfiles", "env", "path", "dirty", "all_objs", "by_type", "tt_cache", "tt_err",
              "names", "go_info", "go_children", "go_roots", "hier_ready", "history",
              "cur_pid", "cur_item", "sort_col", "sort_rev")


class App(_Base):
    def __init__(self):
        super().__init__()
        self.title("Asset Repacker - Unity Repacker Asset")
        try:
            base = getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__)))
            self.iconbitmap(os.path.join(base, "logo.ico"))
        except Exception:
            pass
        self.geometry("1180x760")
        self.minsize(900, 560)

        self.docs = []        # daftar state file yang terbuka
        self.cur_doc = -1
        self._tab_ctx = None
        self.xhistory = []    # riwayat lompatan antar file: (path_file, pid)
        self.prop_paths = {}
        self.rel_paths = {}
        self._ctree_owner = None   # GameObject yang lagi ditampilkan di panel Komponen

        self.scale = tk.StringVar(value="1.0")
        self.flip_x = tk.BooleanVar(value=True)
        self.flip_v = tk.BooleanVar(value=False)
        self.dae_mode = tk.StringVar(value=DAE_RESET)
        self.tex_format = tk.StringVar(value=ASLI)
        self.tex_mips = tk.BooleanVar(value=True)
        self.search = tk.StringVar()
        self.gsearch = tk.StringVar()
        self.type_filter = tk.StringVar(value="Semua tipe")
        self.all_search = tk.StringVar()
        self.all_type_filter = tk.StringVar(value="Semua tipe")
        self.status = tk.StringVar(value="Siap.")
        self._af_sel_di = None   # file aktif di panel kiri tab Semua File

        self.plugins, plugin_errors = load_plugins()
        self._restore(self._new_state())

        self._style()
        self._build_menu()
        self._build_ui()
        self._setup_dnd()
        self.search.trace_add("write", lambda *_: self.reload_assets())
        self.gsearch.trace_add("write", lambda *_: self.reload_hier())
        self.all_search.trace_add("write", lambda *_: self.reload_allfiles())
        self.bind("<Control-o>", lambda e: self.open_file())
        self.bind("<Control-s>", lambda e: self.save())
        self.bind("<Control-w>", lambda e: self.close_doc(self.cur_doc))
        self.bind("<Control-f>", lambda e: self.search_all())
        self.protocol("WM_DELETE_WINDOW", self.on_close)
        self.say("Plugin aktif: %s" % ", ".join(p.name for p in self.plugins))
        for er in plugin_errors:
            self.say(er)

    # ------------------------------------------------------------ state per file
    def _new_state(self, env=None, path=None, all_objs=None):
        all_objs = all_objs or {}
        by_type = {}
        for pid, o in all_objs.items():
            by_type.setdefault(o.type.name, set()).add(pid)
        return dict(sfiles=self._sfiles_of(all_objs), env=env, path=path, dirty=False,
                    all_objs=all_objs, by_type=by_type,
                    tt_cache={}, tt_err={}, names={}, go_info={}, go_children={},
                    go_roots=[], hier_ready=False, history=[], cur_pid=None,
                    cur_item=None, sort_col="pid", sort_rev=False)

    def _stash(self):
        if 0 <= self.cur_doc < len(self.docs):
            for k in STATE_KEYS:
                self.docs[self.cur_doc][k] = getattr(self, k)

    def _restore(self, st):
        for k in STATE_KEYS:
            setattr(self, k, st[k])

    def _refresh_view(self):
        """Bangun ulang semua panel dari state file aktif."""
        cp, ci = self.cur_pid, self.cur_item
        for t in (self.gtree, self.ctree, self.props, self.reltree):
            t.delete(*t.get_children())
        self.prop_paths = {}
        self.rel_paths = {}
        self._ctree_owner = None
        self.lbl_obj.config(text="(pilih asset di kiri)")
        self.lbl_file.config(text=os.path.basename(self.path) if self.path
                             else "(belum ada file)")
        if self.env is None:
            self.drop_hint.place(relx=0.5, rely=0.5, anchor="center")
        else:
            self.drop_hint.place_forget()
        self._setup_types()
        self.reload_assets()
        if self.env is None:
            return
        self.cur_pid, self.cur_item = cp, ci
        if self.lnb.select() == str(self.tab_hier):
            self.reload_hier()
            if ci is not None and ci in self.all_objs:
                self._select_item(ci, comp=(cp if cp != ci else None), force=True)
                if self.gtree.exists(str(ci)):
                    self.gtree.selection_set(str(ci))
                return
        if cp is not None and cp in self.all_objs:
            self.show_object(cp)
            if self.atree.exists(str(cp)):
                self.atree.selection_set(str(cp))

    def _refresh_tabs(self):
        self._stash()
        for i, d in enumerate(self.docs):
            nm = os.path.basename(d["path"] or "")
            try:
                self.dnb.tab(i, text=nm + ("*" if d["dirty"] else ""))
            except tk.TclError:
                pass

    def _select_doc(self, i):
        if not (0 <= i < len(self.docs)):
            return
        try:
            self.dnb.select(i)
        except tk.TclError:
            pass
        self.switch_doc(i)

    def switch_doc(self, i):
        if i == self.cur_doc or not (0 <= i < len(self.docs)):
            return
        self._stash()
        self.cur_doc = i
        self._restore(self.docs[i])
        self._refresh_view()
        self._refresh_tabs()
        self._update_title()

    def _on_doc_tab(self, event=None):
        if not self.dnb.tabs():
            return
        try:
            i = self.dnb.index(self.dnb.select())
        except tk.TclError:
            return
        if i != self.cur_doc:
            self.switch_doc(i)

    def on_tab_menu(self, event):
        try:
            i = self.dnb.index("@%d,%d" % (event.x, event.y))
        except tk.TclError:
            return
        self._tab_ctx = i
        self.tmenu.tk_popup(event.x_root, event.y_root)

    def on_tab_middle(self, event):
        try:
            i = self.dnb.index("@%d,%d" % (event.x, event.y))
        except tk.TclError:
            return
        self.close_doc(i)

    def _save_ctx_doc(self):
        if self._tab_ctx is not None:
            self._select_doc(self._tab_ctx)
            self.save()

    def close_doc(self, i):
        if not (0 <= i < len(self.docs)):
            return False
        if i != self.cur_doc:
            self._select_doc(i)
        if not self.confirm_discard():
            return False
        self._stash()
        self.dnb.forget(i)
        del self.docs[i]
        if not self.docs:
            self.cur_doc = -1
            self._restore(self._new_state())
        else:
            ni = min(i, len(self.docs) - 1)
            self.cur_doc = ni
            self._restore(self.docs[ni])
            self.dnb.select(ni)
        self._refresh_view()
        self._refresh_tabs()
        self._update_title()
        self._setup_all_types()
        self.reload_allfiles()
        return True

    # ------------------------------------------------------------------ UI
    def _style(self):
        st = ttk.Style(self)
        for th in ("vista", "xpnative", "clam"):
            if th in st.theme_names():
                st.theme_use(th)
                break
        st.configure("Treeview", rowheight=20)
        st.configure("Toolbar.TButton", padding=(8, 3))

    def _build_menu(self):
        mb = tk.Menu(self)
        m = tk.Menu(mb, tearoff=0)
        m.add_command(label="Open (bisa banyak file)...", accelerator="Ctrl+O",
                      command=self.open_file)
        m.add_command(label="Open folder (semua file Unity di dalamnya)...",
                      command=self.open_folder)
        m.add_command(label="Buka dependency file ini yang belum terbuka",
                      command=lambda: self.open_missing_deps())
        m.add_separator()
        m.add_command(label="Save", accelerator="Ctrl+S", command=self.save)
        m.add_command(label="Save As...", command=self.save_as)
        m.add_command(label="Save All", command=self.save_all)
        m.add_command(label="Close file ini", accelerator="Ctrl+W",
                      command=lambda: self.close_doc(self.cur_doc))
        m.add_separator()
        m.add_command(label="Exit", command=self.on_close)
        mb.add_cascade(label="File", menu=m)

        m = tk.Menu(mb, tearoff=0)
        m.add_command(label="Import ke asset terpilih...", command=self.import_selected)
        m.add_command(label="Export asset terpilih...", command=self.export_selected)
        m.add_separator()
        m.add_command(label="Import Raw ke asset terpilih...", command=self.import_raw)
        m.add_command(label="Export Raw asset terpilih...", command=self.export_raw)
        m.add_separator()
        m.add_command(label="Array: Tambah item", accelerator="Ins", command=self.add_item)
        m.add_command(label="Array: Duplikat item", command=self.dup_item)
        m.add_command(label="Array: Hapus item", accelerator="Del", command=self.del_item)
        m.add_command(label="Array: Geser naik", command=lambda: self.move_item(-1))
        m.add_command(label="Array: Geser turun", command=lambda: self.move_item(1))
        mb.add_cascade(label="Edit", menu=m)

        m = tk.Menu(mb, tearoff=0)
        m.add_command(label="Buka semua field", command=lambda: self.expand_all(True))
        m.add_command(label="Tutup semua field", command=lambda: self.expand_all(False))
        m.add_command(label="Kembali", command=self.go_back)
        m.add_separator()
        m.add_command(label="Dependencies file ini...", command=self.deps_dialog)
        m.add_command(label="Cari di semua file terbuka...", accelerator="Ctrl+F",
                      command=self.search_all)
        m.add_separator()
        m.add_command(label="Tab Semua File (gabungan semua file terbuka)",
                      command=lambda: self.lnb.select(self.tab_allfiles))
        m.add_command(label="Tab Terkait (Hierarchy+Mesh+Material+Texture bareng)",
                      command=lambda: self.lnb.select(self.tab_related))
        mb.add_cascade(label="View", menu=m)

        m = tk.Menu(mb, tearoff=0)
        for pl in self.plugins:
            sm = tk.Menu(m, tearoff=0)
            sm.add_command(label="Import ke %s terpilih..." % pl.type_name,
                           command=lambda pl=pl: self.plugin_import(pl))
            sm.add_command(label="Export %s terpilih..." % pl.type_name,
                           command=lambda pl=pl: self.plugin_export(pl))
            sm.add_separator()
            sm.add_command(label="Import dari folder (cocokkan nama file)...",
                           command=lambda pl=pl: self.plugin_import_folder(pl))
            sm.add_command(label="Export semua %s ke folder..." % pl.type_name,
                           command=lambda pl=pl: self.plugin_export_all(pl))
            m.add_cascade(label="%s  [%s]" % (pl.name, pl.type_name), menu=sm)
        m.add_separator()
        m.add_command(label="Info folder plugin...", command=self.plugin_info)
        mb.add_cascade(label="Plugin", menu=m)

        m = tk.Menu(mb, tearoff=0)
        m.add_command(label="Opsi import 3D (.obj/.dae)...", command=self.import_options)
        m.add_command(label="Opsi import texture (format)...", command=self.texture_options)
        m.add_command(label="Cari pemakai Mesh terpilih", command=self.find_users)
        mb.add_cascade(label="Tools", menu=m)

        m = tk.Menu(mb, tearoff=0)
        m.add_command(label="Tentang", command=lambda: messagebox.showinfo(
            "Tentang", "Asset Repacker\nDrag & drop: %s\nPlugin:\n  %s"
            % (DND_MODE or "tidak aktif (pip install tkinterdnd2)",
               "\n  ".join("%s [%s]" % (p.name, p.type_name) for p in self.plugins))))
        mb.add_cascade(label="Help", menu=m)
        self.config(menu=mb)

    def plugin_info(self):
        d = plugins_dir()
        messagebox.showinfo(
            "Folder plugin",
            "Taruh file .py plugin di:\n\n%s\n\nFile harus punya daftar  PLUGINS = [...]  "
            "berisi instance subclass Plugin (lihat contoh di bagian atas skrip).\n"
            "Restart aplikasi setelah menambah plugin." % d)

    def _tb(self, parent, text, cmd, pad=(0, 4)):
        b = ttk.Button(parent, text=text, command=cmd, style="Toolbar.TButton")
        b.pack(side="left", padx=pad)
        return b

    def _sep(self, parent):
        ttk.Separator(parent, orient="vertical").pack(side="left", fill="y", padx=6, pady=2)

    def _build_ui(self):
        # toolbar
        tb = ttk.Frame(self, padding=(6, 4))
        tb.pack(fill="x")
        self._tb(tb, "Open", self.open_file)
        self._tb(tb, "Save", self.save)
        self._tb(tb, "Save All", self.save_all)
        self._sep(tb)
        self._tb(tb, "Import", self.import_selected)
        self._tb(tb, "Export", self.export_selected)
        self._tb(tb, "Import Raw", self.import_raw)
        self._tb(tb, "Export Raw", self.export_raw)
        self._sep(tb)
        self._tb(tb, "+ Item", self.add_item)
        self._tb(tb, "Duplikat", self.dup_item)
        self._tb(tb, "Hapus", self.del_item)
        self._tb(tb, "\u25B2", lambda: self.move_item(-1), pad=(0, 2))
        self._tb(tb, "\u25BC", lambda: self.move_item(1), pad=(0, 2))
        self._sep(tb)
        self._tb(tb, "Ikuti PPtr", self.follow_ptr)
        self._tb(tb, "Kembali", self.go_back)
        self._sep(tb)
        self._tb(tb, "Dependencies", self.deps_dialog)
        self._tb(tb, "Cari Semua", self.search_all)
        self.lbl_file = ttk.Label(tb, text="(belum ada file)")
        self.lbl_file.pack(side="right", padx=8)

        # tab file yang terbuka
        self.dnb = ttk.Notebook(self)
        self.dnb.pack(fill="x", padx=6, pady=(0, 2))
        self.dnb.bind("<<NotebookTabChanged>>", self._on_doc_tab)
        self.dnb.bind("<Button-3>", self.on_tab_menu)
        self.dnb.bind("<Button-2>", self.on_tab_middle)
        self.tmenu = tk.Menu(self, tearoff=0)
        self.tmenu.add_command(label="Save", command=self._save_ctx_doc)
        self.tmenu.add_command(label="Tutup file ini",
                               command=lambda: self.close_doc(self._tab_ctx))

        # status bar + log (bawah)
        sb = ttk.Label(self, textvariable=self.status, relief="sunken", anchor="w",
                       padding=(6, 2))
        sb.pack(side="bottom", fill="x")
        self.log = tk.Text(self, height=5, state="disabled", wrap="word")
        self.log.pack(side="bottom", fill="x", padx=6, pady=(2, 4))

        pw = ttk.PanedWindow(self, orient="horizontal")
        pw.pack(fill="both", expand=True, padx=6, pady=(0, 2))
        left = ttk.Frame(pw)
        right = ttk.Frame(pw)
        pw.add(left, weight=2)
        pw.add(right, weight=3)

        # ---------------- kiri: notebook Asset List / Hierarchy / Semua File / Terkait
        self.lnb = ttk.Notebook(left)
        self.lnb.pack(fill="both", expand=True)
        self.tab_assets = ttk.Frame(self.lnb)
        self.tab_hier = ttk.Frame(self.lnb)
        self.tab_allfiles = ttk.Frame(self.lnb)
        self.tab_related = ttk.Frame(self.lnb)
        self.lnb.add(self.tab_assets, text="Asset List")
        self.lnb.add(self.tab_hier, text="Scene Hierarchy")
        self.lnb.add(self.tab_allfiles, text="Semua File")
        self.lnb.add(self.tab_related, text="Terkait")
        self.lnb.bind("<<NotebookTabChanged>>", self.on_ltab)

        # asset list
        fb = ttk.Frame(self.tab_assets, padding=(0, 4))
        fb.pack(fill="x")
        ttk.Label(fb, text="Tipe:").pack(side="left")
        self.cmb_type = ttk.Combobox(fb, textvariable=self.type_filter, state="readonly",
                                     width=22, values=["Semua tipe"])
        self.cmb_type.pack(side="left", padx=(4, 10))
        self.cmb_type.bind("<<ComboboxSelected>>", lambda e: self.reload_assets())
        ttk.Label(fb, text="Cari:").pack(side="left")
        ttk.Entry(fb, textvariable=self.search, width=20).pack(side="left", padx=4)

        af = ttk.Frame(self.tab_assets)
        af.pack(fill="both", expand=True)
        cols = ("name", "type", "pid", "size")
        self.atree = ttk.Treeview(af, columns=cols, show="headings", selectmode="browse")
        for c, t, w in (("name", "Name", 200), ("type", "Type", 110),
                        ("pid", "Path ID", 120), ("size", "Size (bytes)", 90)):
            self.atree.heading(c, text=t, command=lambda c=c: self.sort_by(c))
            self.atree.column(c, width=w, anchor="w")
        asb = ttk.Scrollbar(af, orient="vertical", command=self.atree.yview)
        self.atree.configure(yscrollcommand=asb.set)
        self.atree.pack(side="left", fill="both", expand=True)
        asb.pack(side="left", fill="y")
        self.atree.bind("<<TreeviewSelect>>", self.on_atree_select)
        self.atree.bind("<Button-3>", self.on_asset_menu)
        self.drop_hint = ttk.Label(af, text="Drag & drop file .assets / .bundle ke sini\n"
                                            "(boleh banyak file) atau File > Open",
                                   justify="center", foreground="#777777")
        self.drop_hint.place(relx=0.5, rely=0.5, anchor="center")

        self.amenu = tk.Menu(self, tearoff=0)

        # hierarchy
        hb = ttk.Frame(self.tab_hier, padding=(0, 4))
        hb.pack(fill="x")
        ttk.Label(hb, text="Cari nama:").pack(side="left")
        ttk.Entry(hb, textvariable=self.gsearch, width=26).pack(side="left", padx=4)
        gf = ttk.Frame(self.tab_hier)
        gf.pack(fill="both", expand=True)
        self.gtree = ttk.Treeview(gf, columns=("pid", "info"), show="tree headings",
                                  selectmode="browse")
        self.gtree.heading("#0", text="Nama")
        self.gtree.heading("pid", text="Path ID")
        self.gtree.heading("info", text="Info")
        self.gtree.column("#0", width=220, anchor="w")
        self.gtree.column("pid", width=100, anchor="w")
        self.gtree.column("info", width=70, anchor="w")
        gsb = ttk.Scrollbar(gf, orient="vertical", command=self.gtree.yview)
        self.gtree.configure(yscrollcommand=gsb.set)
        self.gtree.pack(side="left", fill="both", expand=True)
        gsb.pack(side="left", fill="y")
        self.gtree.bind("<<TreeviewSelect>>", self.on_gtree_select)

        # semua file: layout ala ABE — kiri daftar file, kanan asset dari file dipilih
        af_pw = ttk.PanedWindow(self.tab_allfiles, orient="horizontal")
        af_pw.pack(fill="both", expand=True)

        # ── KIRI: "Files and Components" ─────────────────────────────────────
        af_left = ttk.Frame(af_pw)
        af_pw.add(af_left, weight=1)
        ttk.Label(af_left, text="Files and Components",
                  anchor="w", padding=(4, 4, 4, 2)).pack(fill="x")
        fl_f = ttk.Frame(af_left)
        fl_f.pack(fill="both", expand=True)
        self.filetree = ttk.Treeview(fl_f, columns=("fileid",),
                                     show="tree headings", selectmode="browse")
        self.filetree.heading("#0",     text="File")
        self.filetree.heading("fileid", text="File ID")
        self.filetree.column("#0",     width=190, anchor="w", stretch=True)
        self.filetree.column("fileid", width=55,  anchor="center", stretch=False)
        fl_sb = ttk.Scrollbar(fl_f, orient="vertical", command=self.filetree.yview)
        self.filetree.configure(yscrollcommand=fl_sb.set)
        self.filetree.pack(side="left", fill="both", expand=True)
        fl_sb.pack(side="left", fill="y")
        self.filetree.bind("<<TreeviewSelect>>", self._on_filetree_select)

        # ── KANAN: filter + asset list ────────────────────────────────────────
        af_right = ttk.Frame(af_pw)
        af_pw.add(af_right, weight=3)
        gfb = ttk.Frame(af_right, padding=(0, 4))
        gfb.pack(fill="x")
        ttk.Label(gfb, text="Tipe:").pack(side="left")
        self.cmb_all_type = ttk.Combobox(gfb, textvariable=self.all_type_filter,
                                         state="readonly", width=18,
                                         values=["Semua tipe"])
        self.cmb_all_type.pack(side="left", padx=(4, 10))
        self.cmb_all_type.bind("<<ComboboxSelected>>", lambda e: self._reload_af_tree())
        ttk.Label(gfb, text="Cari:").pack(side="left")
        ttk.Entry(gfb, textvariable=self.all_search, width=18).pack(side="left", padx=4)
        ttk.Button(gfb, text="Refresh", command=self.reload_allfiles).pack(
            side="left", padx=(8, 0))
        aaf = ttk.Frame(af_right)
        aaf.pack(fill="both", expand=True)
        acols = ("name", "type", "pid", "size")
        self.alltree = ttk.Treeview(aaf, columns=acols, show="headings", selectmode="browse")
        for c, t, w in (("name", "Name", 180), ("type", "Type", 110),
                        ("pid", "Path ID", 80), ("size", "Size (bytes)", 85)):
            self.alltree.heading(c, text=t)
            self.alltree.column(c, width=w, anchor="w")
        aasb = ttk.Scrollbar(aaf, orient="vertical", command=self.alltree.yview)
        self.alltree.configure(yscrollcommand=aasb.set)
        self.alltree.pack(side="left", fill="both", expand=True)
        aasb.pack(side="left", fill="y")
        self.alltree.bind("<<TreeviewSelect>>", self.on_alltree_select)

        # terkait: pratinjau gabungan GameObject -> Mesh -> Material -> Texture
        ttk.Label(self.tab_related, foreground="#777777", justify="left", wraplength=260,
                  padding=(0, 4),
                  text="Pratinjau asset yang terhubung dengan asset yang sedang dipilih "
                       "(mis. GameObject > komponen > Mesh > Material > Texture), "
                       "sekaligus dalam satu pohon. Klik dua kali untuk lompat ke situ."
                  ).pack(fill="x")
        rf = ttk.Frame(self.tab_related)
        rf.pack(fill="both", expand=True)
        self.reltree = ttk.Treeview(rf, columns=("pid",), show="tree headings",
                                    selectmode="browse")
        self.reltree.heading("#0", text="Nama / tipe")
        self.reltree.heading("pid", text="Path ID")
        self.reltree.column("#0", width=230, anchor="w")
        self.reltree.column("pid", width=80, anchor="w")
        rsb = ttk.Scrollbar(rf, orient="vertical", command=self.reltree.yview)
        self.reltree.configure(yscrollcommand=rsb.set)
        self.reltree.pack(side="left", fill="both", expand=True)
        rsb.pack(side="left", fill="y")
        self.reltree.bind("<Double-1>", self.on_reltree_open)
        self.reltree.bind("<Return>", self.on_reltree_open)

        # panel Komponen: selalu terlihat di bawah notebook kiri, bukan cuma di
        # Scene Hierarchy, jadi tetap muncul saat menjelajah dari Asset List / Semua File
        compf = ttk.Labelframe(left, text="Komponen (dari GameObject asset yang dipilih)",
                               padding=(2, 2))
        compf.pack(fill="both", expand=False, pady=(4, 0))
        self.ctree = ttk.Treeview(compf, columns=("type", "pid"), show="headings",
                                  selectmode="browse", height=6)
        self.ctree.heading("type", text="Komponen")
        self.ctree.heading("pid", text="Path ID")
        self.ctree.column("type", width=220, anchor="w")
        self.ctree.column("pid", width=110, anchor="w")
        csb = ttk.Scrollbar(compf, orient="vertical", command=self.ctree.yview)
        self.ctree.configure(yscrollcommand=csb.set)
        self.ctree.pack(side="left", fill="both", expand=True)
        csb.pack(side="left", fill="y")
        self.ctree.bind("<<TreeviewSelect>>", self.on_ctree_select)

        # ---------------- kanan: editor data
        self.rnb = ttk.Notebook(right)
        self.rnb.pack(fill="both", expand=True)
        field_tab = ttk.Frame(self.rnb)
        self.rnb.add(field_tab, text="Field")
        self.preview = None
        if PreviewPanel is not None:
            self.preview = PreviewPanel(self.rnb, self, read_tree)
            self.rnb.add(self.preview, text="Preview")
        else:
            self.after(500, lambda: self.say("Preview nonaktif: %s (pip install numpy pillow)"
                                             % _PREVIEW_ERR))
        self.lbl_obj = ttk.Label(field_tab, text="(pilih asset di kiri)", padding=(6, 4, 0, 4))
        self.lbl_obj.pack(fill="x")
        pf = ttk.Frame(field_tab)
        pf.pack(fill="both", expand=True)
        self.props = ttk.Treeview(pf, columns=("value", "type"), show="tree headings",
                                  selectmode="browse")
        self.props.heading("#0", text="Field")
        self.props.heading("value", text="Nilai")
        self.props.heading("type", text="Tipe")
        self.props.column("#0", width=210, anchor="w")
        self.props.column("value", width=260, anchor="w")
        self.props.column("type", width=60, anchor="w")
        psb = ttk.Scrollbar(pf, orient="vertical", command=self.props.yview)
        self.props.configure(yscrollcommand=psb.set)
        self.props.pack(side="left", fill="both", expand=True)
        psb.pack(side="left", fill="y")
        self.props.bind("<Double-1>", self.edit_prop)
        self.props.bind("<Return>", lambda e: self.edit_prop())
        self.props.bind("<Insert>", lambda e: self.add_item())
        self.props.bind("<Delete>", lambda e: self.del_item())

        pb = ttk.Frame(field_tab, padding=(0, 4, 0, 4))
        pb.pack(fill="x")
        ttk.Button(pb, text="Edit nilai", command=self.edit_prop).pack(side="left")
        ttk.Button(pb, text="+ Item", command=self.add_item).pack(side="left", padx=(6, 0))
        ttk.Button(pb, text="Duplikat", command=self.dup_item).pack(side="left", padx=(6, 0))
        ttk.Button(pb, text="Hapus", command=self.del_item).pack(side="left", padx=(6, 0))
        ttk.Button(pb, text="\u25B2", width=3, command=lambda: self.move_item(-1)
                   ).pack(side="left", padx=(6, 0))
        ttk.Button(pb, text="\u25BC", width=3, command=lambda: self.move_item(1)
                   ).pack(side="left", padx=(2, 0))
        ttk.Button(pb, text="Buka semua", command=lambda: self.expand_all(True)
                   ).pack(side="left", padx=(10, 0))
        ttk.Button(pb, text="Tutup semua", command=lambda: self.expand_all(False)
                   ).pack(side="left", padx=(6, 0))

    def say(self, msg):
        self.log.configure(state="normal")
        self.log.insert("end", msg + "\n")
        self.log.see("end")
        self.log.configure(state="disabled")
        self.status.set(msg)
        self.update_idletasks()

    def ask(self, title, text):
        return messagebox.askyesno(title, text)

    def get_scale(self):
        try:
            return float(self.scale.get().replace(",", "."))
        except ValueError:
            raise ValueError("Isi Scale (Tools > Opsi import 3D) dengan angka.")

    def _update_title(self):
        name = os.path.basename(self.path) if self.path else ""
        extra = " [%d file]" % len(self.docs) if len(self.docs) > 1 else ""
        self.title("Asset Repacker - %s%s%s" % (name + ("*" if self.dirty else ""),
                                          "" if name else "Unity Asset Extractor", extra))

    def _set_dirty(self, v=True):
        self.dirty = v
        if v and getattr(self, "preview", None) is not None:
            self.preview.invalidate()       # data berubah: cache scene preview tidak valid lagi
        self._refresh_tabs()
        self._update_title()

    # ------------------------------------------------------------ drag & drop
    def _setup_dnd(self):
        if DND_MODE == "tkdnd":
            self.drop_target_register(DND_FILES)
            self.dnd_bind("<<Drop>>",
                          lambda e: self.on_drop(list(self.tk.splitlist(e.data))))
        elif DND_MODE == "windnd":
            def cb(files):
                fl = []
                for f in files:
                    if isinstance(f, bytes):
                        try:
                            f = f.decode("utf-8")
                        except UnicodeDecodeError:
                            f = f.decode("mbcs", "replace")
                    fl.append(f)
                self.after(10, lambda: self.on_drop(fl))
            windnd.hook_dropfiles(self, func=cb)
        else:
            self.say("Drag & drop nonaktif. Pasang dengan:  pip install tkinterdnd2")

    def plugin_for_ext(self, ext):
        ext = ext.lower()
        for pl in self.plugins:
            if ext in pl.import_exts:
                return pl
        return None

    def on_drop(self, files):
        files = [f for f in files if os.path.isfile(f)]
        if not files:
            return
        dats = [f for f in files if f.lower().endswith(".dat")]
        if len(dats) == 1 and self.env is not None:
            o = self._current_obj()
            if o is not None:
                r = messagebox.askyesnocancel(
                    "File .dat",
                    "Import '%s' sebagai Raw ke %s '%s' (#%d)?\n\nYa = Import Raw\n"
                    "Tidak = buka sebagai file Unity\nBatal = lewati file ini"
                    % (os.path.basename(dats[0]), o.type.name, self.name_of(o.path_id), o.path_id))
                if r is not None:
                    if r:
                        files = [f for f in files if f != dats[0]]
                        self.import_raw(dats[0])
                else:
                    files = [f for f in files if f != dats[0]]
                if not files:
                    return
        imports, others = [], []
        for f in files:
            pl = self.plugin_for_ext(os.path.splitext(f)[1])
            if pl is not None:
                imports.append((pl, f))
            else:
                others.append(f)
        if others:
            self.open_paths(others)
        if imports:
            if self.env is None:
                messagebox.showinfo("Belum ada file", "Drop file .assets / bundle dulu, "
                                    "baru drop file yang mau di-import.")
                return
            if len(imports) > 1:
                self.say("Beberapa file import di-drop; hanya yang pertama diproses. "
                         "Untuk banyak file pakai Plugin > Import dari folder.")
            pl, f = imports[0]
            self.plugin_import(pl, f, confirm_target=True)

    # ----------------------------------------------------------- Buka file
    def open_file(self):
        ps = filedialog.askopenfilenames(
            title="Pilih satu atau lebih file .assets / bundle",
            filetypes=[("Unity assets", "*.assets *.bundle *.unity3d *.assetbundle *.resource"),
                       ("Semua file", "*.*")])
        if ps:
            self.open_paths(list(ps))

    def open_paths(self, paths):
        for p in paths:
            self._load(p)

    def open_path(self, p):
        self._load(p)

    def _load(self, p, quiet=False):
        key = os.path.normcase(os.path.abspath(p))
        for i, d in enumerate(self.docs):
            if d["path"] and os.path.normcase(os.path.abspath(d["path"])) == key:
                self._select_doc(i)
                self.say("%s sudah terbuka, pindah ke tab-nya." % os.path.basename(p))
                return True
        self.config(cursor="watch")
        self.say("Membuka %s ..." % p)
        try:
            env = load_env(p)
            all_objs = {o.path_id: o for o in env.objects}
        except Exception as e:
            if not quiet:
                messagebox.showerror("Gagal membuka file", "%s\n\n%s" % (p, e))
            self.say("GAGAL membuka %s: %s" % (os.path.basename(p), e))
            return False
        finally:
            self.config(cursor="")
        if quiet and not all_objs:
            self.say("Dilewati (tidak ada objek Unity): %s" % os.path.basename(p))
            return False
        self._stash()
        st = self._new_state(env, p, all_objs)
        self.docs.append(st)
        self.cur_doc = len(self.docs) - 1
        self._restore(st)
        fr = ttk.Frame(self.dnb, height=1)
        self.dnb.add(fr, text=os.path.basename(p))
        self.dnb.select(fr)
        self._refresh_view()
        self._refresh_tabs()
        self._update_title()
        self._setup_all_types()
        self.reload_allfiles()
        self.say("Selesai: %s - %d objek, %d mesh, %d texture."
                 % (os.path.basename(p), len(all_objs),
                    len(self.by_type.get("Mesh", ())),
                    len(self.by_type.get("Texture2D", ()))))
        return True

    # ------------------------------------------------------------ helper tipe
    @staticmethod
    def _is_ptr(v):
        return isinstance(v, dict) and set(v.keys()) == {"m_FileID", "m_PathID"}

    def tt(self, pid):
        if pid in self.tt_cache:
            return self.tt_cache[pid]
        if pid in self.tt_err:
            raise RuntimeError(self.tt_err[pid])
        try:
            t = read_tree(self.all_objs[pid])
        except Exception as e:
            self.tt_err[pid] = str(e) or e.__class__.__name__
            raise
        self.tt_cache[pid] = t
        return t

    def name_of(self, pid):
        if pid in self.names:
            return self.names[pid]
        nm = ""
        t = self.tt_cache.get(pid)
        if isinstance(t, dict):
            nm = t.get("m_Name", "") or ""
        else:
            o = self.all_objs.get(pid)
            pk = getattr(o, "peek_name", None) if o is not None else None
            if pk:
                try:
                    nm = pk() or ""
                except Exception:
                    nm = ""
        self.names[pid] = nm
        return nm

    # ------------------------------------------------------------ asset list
    def _setup_types(self):
        counts = {}
        for o in self.all_objs.values():
            counts[o.type.name] = counts.get(o.type.name, 0) + 1
        vals = ["Semua tipe"] + ["%s (%d)" % (t, counts[t]) for t in sorted(counts)]
        self.cmb_type["values"] = vals
        self.type_filter.set("Semua tipe")

    def sort_by(self, col):
        if self.sort_col == col:
            self.sort_rev = not self.sort_rev
        else:
            self.sort_col, self.sort_rev = col, False
        self.reload_assets()

    def reload_assets(self):
        self.atree.delete(*self.atree.get_children())
        if self.env is None:
            return
        q = self.search.get().strip().lower()
        tf = self.type_filter.get()
        tname = None if tf.startswith("Semua") else tf.rsplit(" (", 1)[0]
        rows = []
        for pid, o in self.all_objs.items():
            tn = o.type.name
            if tname and tn != tname:
                continue
            nm = self.name_of(pid)
            if q and q not in nm.lower() and q not in tn.lower() and q not in str(pid):
                continue
            rows.append((nm, tn, pid, getattr(o, "byte_size", 0) or 0))
        idx = {"name": 0, "type": 1, "pid": 2, "size": 3}[self.sort_col]
        rows.sort(key=lambda r: str(r[idx]).lower() if idx < 2 else r[idx],
                  reverse=self.sort_rev)
        for r in rows[:5000]:
            self.atree.insert("", "end", iid=str(r[2]), values=r)
        if len(rows) > 5000:
            self.say("Daftar dipotong 5000 dari %d baris (pakai filter/cari)." % len(rows))

    # ------------------------------------------- tab "Semua File" (gabungan semua tab)
    def _setup_all_types(self):
        counts = {}
        for d in self.docs:
            for o in d["all_objs"].values():
                counts[o.type.name] = counts.get(o.type.name, 0) + 1
        vals = ["Semua tipe"] + sorted(counts)
        self.cmb_all_type["values"] = vals
        if self.all_type_filter.get() not in vals:
            self.all_type_filter.set("Semua tipe")

    # ── Tab "Semua File" ─────────────────────────────────────────────────────

    def reload_allfiles(self):
        """Refresh seluruh tab Semua File (file list kiri + asset list kanan)."""
        if not hasattr(self, "alltree"):
            return
        self._rebuild_filetree()
        self._reload_af_tree()

    def _rebuild_filetree(self):
        """Isi ulang panel kiri: daftar file terbuka ala ABE 'Files and Components'."""
        if not hasattr(self, "filetree"):
            return
        self.filetree.delete(*self.filetree.get_children())
        for di, d in enumerate(self.docs):
            fn = os.path.basename(d["path"] or "") or "(tanpa nama)"
            ext = os.path.splitext(fn)[1].lstrip(".") or "assets"
            label = "%s (%s)" % (fn, ext)
            self.filetree.insert("", "end", iid="f%d" % di,
                                 text=label, values=(di + 1,))

    def _on_filetree_select(self, event=None):
        """Klik file di panel kiri → switch tab + tampilkan assetnya di kanan."""
        sel = self.filetree.selection()
        if not sel:
            return
        try:
            di = int(sel[0][1:])   # "f0" → 0
        except (ValueError, IndexError):
            return
        self._af_sel_di = di
        if 0 <= di < len(self.docs):
            self._select_doc(di)
        self._reload_af_tree()

    def _reload_af_tree(self):
        """Isi asset list (panel kanan) sesuai file aktif di panel kiri."""
        if not hasattr(self, "alltree"):
            return
        self.alltree.delete(*self.alltree.get_children())
        if not self.docs:
            return
        q = self.all_search.get().strip().lower()
        tname = self.all_type_filter.get()
        tname = None if tname.startswith("Semua") else tname
        di_filter = self._af_sel_di

        rows = []
        for di, d in enumerate(self.docs):
            if di_filter is not None and di != di_filter:
                continue
            fn = os.path.basename(d["path"] or "") or "(tanpa nama)"
            for pid, o in d["all_objs"].items():
                tn = o.type.name
                if tname and tn != tname:
                    continue
                nm = self._peek_name(d, pid)
                if q and q not in nm.lower() and q not in tn.lower() \
                        and q not in str(pid) and q not in fn.lower():
                    continue
                sz = getattr(o, "byte_size", 0) or 0
                rows.append((nm, tn, pid, sz, di))
        rows.sort(key=lambda r: (r[4], r[2]))   # sort by file lalu path id
        for nm, tn, pid, sz, di in rows[:5000]:
            self.alltree.insert("", "end", iid="%d:%d" % (di, pid),
                                values=(nm, tn, pid, sz))
        if len(rows) > 5000:
            self.say("Daftar Semua File dipotong 5000 baris (pakai filter/cari).")

    def on_alltree_select(self, event=None):
        sel = self.alltree.selection()
        if not sel:
            return
        try:
            di, pid = (int(x) for x in sel[0].split(":"))
        except ValueError:
            return
        if not (0 <= di < len(self.docs)):
            return
        if di != self.cur_doc:
            self._select_doc(di)
        if pid in self.all_objs:
            self.goto_object(pid)

    def on_atree_select(self, event=None):
        sel = self.atree.selection()
        if sel:
            self.show_object(int(sel[0]))

    def plugins_for(self, type_name):
        return [p for p in self.plugins if p.type_name == type_name]

    def on_asset_menu(self, event):
        iid = self.atree.identify_row(event.y)
        if not iid:
            return
        self.atree.selection_set(iid)
        tn = self.all_objs[int(iid)].type.name
        self.amenu.delete(0, "end")
        added = False
        for pl in self.plugins_for(tn):
            self.amenu.add_command(label="Import %s ke asset ini..." % pl.name,
                                   command=lambda pl=pl: self.plugin_import(pl))
            self.amenu.add_command(label="Export %s..." % pl.name,
                                   command=lambda pl=pl: self.plugin_export(pl))
            added = True
        if tn == "Mesh":
            self.amenu.add_command(label="Cari pemakai mesh ini", command=self.find_users)
            added = True
        if added:
            self.amenu.add_separator()
        self.amenu.add_command(label="Import Raw ke asset ini...", command=self.import_raw)
        self.amenu.add_command(label="Export Raw...", command=self.export_raw)
        self.amenu.tk_popup(event.x_root, event.y_root)

    def _candidates(self):
        cands = []
        sel = self.atree.selection()
        if self.lnb.select() == str(self.tab_assets) and sel:
            cands.append(int(sel[0]))
        if self.cur_pid is not None:
            cands.append(self.cur_pid)
        if sel:
            cands.append(int(sel[0]))
        return cands

    def _current_obj(self):
        for pid in self._candidates():
            o = self.all_objs.get(pid)
            if o is not None:
                return o
        return None

    def _selected_obj(self, type_name):
        if self.env is None:
            messagebox.showinfo("Belum ada file", "Buka atau drop file dulu.")
            return None
        for pid in self._candidates():
            o = self.all_objs.get(pid)
            if o is not None and o.type.name == type_name:
                return o
        messagebox.showinfo("Pilih asset", "Pilih dulu asset bertipe %s." % type_name)
        return None

    # ------------------------------------------------------ Import / Export (plugin)
    @staticmethod
    def _safe(name):
        return re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", name or "").strip(" .")

    def import_options(self):
        w = tk.Toplevel(self)
        w.title("Opsi import 3D (.obj/.dae)")
        w.transient(self)
        w.resizable(False, False)
        f = ttk.Frame(w, padding=12)
        f.pack()
        ttk.Label(f, text="Scale:").grid(row=0, column=0, sticky="w")
        ttk.Entry(f, textvariable=self.scale, width=10).grid(row=0, column=1, sticky="w", padx=6)
        ttk.Checkbutton(f, text="Flip X (biar tidak mirror)", variable=self.flip_x
                        ).grid(row=1, column=0, columnspan=2, sticky="w", pady=(8, 0))
        ttk.Checkbutton(f, text="Flip V (kalau tekstur terbalik)", variable=self.flip_v
                        ).grid(row=2, column=0, columnspan=2, sticky="w")
        ttk.Label(f, text="Rotasi node DAE:").grid(row=3, column=0, columnspan=2, sticky="w",
                                                    pady=(10, 0))
        ttk.Combobox(f, textvariable=self.dae_mode, values=list(DAE_MODES), state="readonly",
                     width=48).grid(row=4, column=0, columnspan=2, sticky="we", pady=(2, 0))
        ttk.Label(f, justify="left", foreground="#777777",
                  text="Reset: rotasi objek di Blender (0, 30, 90, dst) dibuang, model selalu\n"
                       "tegak dengan rotasi 0. Data mesh dianggap sudah Y-up (seperti model\n"
                       "hasil import FBX dengan X=90). Kalau modelmu Z-up murni dan jadi\n"
                       "rebah, pakai 'Ikuti rotasi node'. Skala node tetap dipakai, posisi tidak."
                  ).grid(row=5, column=0, columnspan=2, sticky="w", pady=(4, 0))
        ttk.Button(f, text="OK", command=w.destroy).grid(row=6, column=1, sticky="e", pady=(10, 0))
        w.grab_set()

    def texture_options(self):
        w = tk.Toplevel(self)
        w.title("Opsi import texture")
        w.transient(self)
        w.resizable(False, False)
        f = ttk.Frame(w, padding=12)
        f.pack()
        ttk.Label(f, text="Format texture hasil import:").grid(row=0, column=0, sticky="w")
        cmb = ttk.Combobox(f, textvariable=self.tex_format, values=tex_format_choices(),
                           state="readonly", width=26, height=20)
        cmb.grid(row=1, column=0, sticky="we", pady=(2, 8))
        ttk.Checkbutton(f, text="Pertahankan jumlah mipmap asli", variable=self.tex_mips
                        ).grid(row=2, column=0, sticky="w")
        ttk.Label(f, justify="left", foreground="#777777",
                  text="'(sama seperti asli)' = pakai format texture yang diganti; kalau gagal\n"
                       "di-encode otomatis jadi RGBA32. Format lain (ASTC/ETC/ETC2/DXT/RGBA16\n"
                       "dll) dipaksa; kalau encoder-nya tidak ada akan muncul error.\n"
                       "Format asli tiap texture tampil di label atas editor field."
                  ).grid(row=3, column=0, sticky="w", pady=(8, 0))
        ttk.Button(f, text="OK", command=w.destroy).grid(row=4, column=0, sticky="e",
                                                         pady=(10, 0))
        w.grab_set()

    def _plugin_of_current(self):
        if self.env is None:
            messagebox.showinfo("Belum ada file", "Buka atau drop file dulu.")
            return None
        o = self._current_obj()
        if o is None:
            messagebox.showinfo("Pilih asset", "Pilih dulu asset yang mau di-import/export.")
            return None
        pls = self.plugins_for(o.type.name)
        if not pls:
            messagebox.showinfo("Tidak ada plugin",
                                "Belum ada plugin untuk tipe %s." % o.type.name)
            return None
        return pls[0]

    def import_selected(self):
        pl = self._plugin_of_current()
        if pl:
            self.plugin_import(pl)

    def export_selected(self):
        pl = self._plugin_of_current()
        if pl:
            self.plugin_export(pl)

    def _after_import(self, o, new_name=None):
        pid = o.path_id
        self.tt_cache.pop(pid, None)
        self.tt_err.pop(pid, None)
        self.names.pop(pid, None)
        if new_name and self.atree.exists(str(pid)):
            self.atree.set(str(pid), "name", new_name)
        if self.cur_pid == pid:
            self.show_object(pid)

    def plugin_import(self, plugin, path=None, confirm_target=False):
        o = self._selected_obj(plugin.type_name)
        if o is None:
            return
        if not path:
            path = filedialog.askopenfilename(
                title="Pilih file untuk %s" % plugin.name,
                filetypes=list(plugin.import_filetypes) + [("Semua file", "*.*")])
        if not path:
            return
        self.config(cursor="watch")
        self.update_idletasks()
        try:
            new_name, msg = plugin.import_asset(self, o, path, True, confirm_target)
        except UserCancel:
            return
        except Exception as e:
            messagebox.showerror("Import gagal", str(e))
            self.say("GAGAL import: %s" % e)
            return
        finally:
            self.config(cursor="")
        self._set_dirty(True)
        self._after_import(o, new_name)
        self.say("OK: %s. Jangan lupa Save." % msg)

    def plugin_export(self, plugin):
        o = self._selected_obj(plugin.type_name)
        if o is None:
            return
        nm = self._safe(self.name_of(o.path_id)) or "%s_%d" % (plugin.type_name, o.path_id)
        p = filedialog.asksaveasfilename(
            title="Export %s" % plugin.name, defaultextension=plugin.default_ext,
            initialfile=nm + plugin.default_ext, filetypes=list(plugin.export_filetypes))
        if not p:
            return
        self.config(cursor="watch")
        self.update_idletasks()
        try:
            plugin.export_asset(self, o, p)
        except Exception as e:
            messagebox.showerror("Export gagal", str(e))
            self.say("GAGAL export: %s" % e)
            return
        finally:
            self.config(cursor="")
        self.say("Diekspor ke %s" % p)

    # ------------------------------------------------------ Export / Import RAW
    def export_raw(self):
        if self.env is None:
            messagebox.showinfo("Belum ada file", "Buka atau drop file dulu.")
            return
        o = self._current_obj()
        if o is None:
            messagebox.showinfo("Pilih asset", "Pilih dulu asset yang mau diekspor raw.")
            return
        tn = o.type.name
        nm = self._safe(self.name_of(o.path_id)) or tn
        p = filedialog.asksaveasfilename(
            title="Export Raw: %s #%d" % (tn, o.path_id), defaultextension=".dat",
            initialfile="%s-%d.dat" % (nm, o.path_id),
            filetypes=[("Raw data", "*.dat"), ("Semua file", "*.*")])
        if not p:
            return
        try:
            data = raw_bytes(o)
            with open(p, "wb") as f:
                f.write(data)
        except Exception as e:
            messagebox.showerror("Export Raw gagal", str(e))
            self.say("GAGAL export raw: %s" % e)
            return
        self.say("Raw diekspor: %s #%d (%d byte) -> %s" % (tn, o.path_id, len(data), p))

    def import_raw(self, path=None, confirm_target=False):
        if self.env is None:
            messagebox.showinfo("Belum ada file", "Buka atau drop file dulu.")
            return
        o = self._current_obj()
        if o is None:
            messagebox.showinfo("Pilih asset", "Pilih dulu asset yang mau ditimpa data raw.")
            return
        tn = o.type.name
        if not path:
            path = filedialog.askopenfilename(
                title="Import Raw ke %s #%d" % (tn, o.path_id),
                filetypes=[("Raw data", "*.dat"), ("Semua file", "*.*")])
        if not path:
            return
        try:
            with open(path, "rb") as f:
                new = f.read()
        except OSError as e:
            messagebox.showerror("Import Raw gagal", str(e))
            return
        if not new:
            messagebox.showerror("Import Raw gagal", "File kosong.")
            return
        try:
            old_len = len(raw_bytes(o))
        except Exception:
            old_len = -1
        nm = self.name_of(o.path_id)
        if confirm_target and not self.ask(
                "Import Raw", "Timpa data mentah %s '%s' (#%d)?\n\n%d byte -> %d byte\nSumber: %s"
                % (tn, nm, o.path_id, old_len, len(new), os.path.basename(path))):
            return
        new_name = None
        try:
            parsed = parse_tree_bytes(o, new)
            if isinstance(parsed, dict) and isinstance(parsed.get("m_Name"), str):
                new_name = parsed["m_Name"]
        except Exception as e:
            if not self.ask("Data tidak cocok",
                            "Data ini tidak bisa dibaca sebagai %s:\n\n%s\n\n"
                            "Biasanya karena file raw berasal dari tipe asset lain atau dari "
                            "versi Unity berbeda. Tetap dipakai? (game bisa crash)"
                            % (tn, (str(e) or e.__class__.__name__)[:300])):
                return
        try:
            o.set_raw_data(new)
        except Exception as e:
            messagebox.showerror("Import Raw gagal", str(e))
            self.say("GAGAL import raw: %s" % e)
            return
        if tn in ("GameObject", "Transform", "RectTransform"):
            self.hier_ready = False   # hierarki dibangun ulang saat tab dibuka lagi
        self._set_dirty(True)
        self._after_import(o, new_name)
        self.say("OK: raw %s diimpor ke %s #%d (%d byte). Jangan lupa Save."
                 % (os.path.basename(path), tn, o.path_id, len(new)))

    def plugin_export_all(self, plugin):
        if self.env is None:
            messagebox.showinfo("Belum ada file", "Buka atau drop file dulu.")
            return
        ids = sorted(self.by_type.get(plugin.type_name, ()))
        if not ids:
            messagebox.showinfo("Kosong", "Tidak ada asset %s di file ini." % plugin.type_name)
            return
        d = filedialog.askdirectory(title="Folder tujuan export %d %s"
                                          % (len(ids), plugin.type_name))
        if not d:
            return
        used = set()
        ok = fail = 0
        self.config(cursor="watch")
        try:
            for n, pid in enumerate(ids):
                nm = self._safe(self.name_of(pid)) or "%s_%d" % (plugin.type_name, pid)
                base = nm if nm.lower() not in used else "%s_%d" % (nm, pid)
                used.add(base.lower())
                try:
                    plugin.export_asset(self, self.all_objs[pid],
                                        os.path.join(d, base + plugin.default_ext))
                    ok += 1
                except Exception as e:
                    fail += 1
                    self.say("Gagal export #%d (%s): %s" % (pid, nm, e))
                if n % 10 == 0:
                    self.status.set("Export %d/%d ..." % (n + 1, len(ids)))
                    self.update_idletasks()
        finally:
            self.config(cursor="")
        self.say("Export selesai: %d berhasil, %d gagal -> %s" % (ok, fail, d))

    def plugin_import_folder(self, plugin):
        if self.env is None:
            messagebox.showinfo("Belum ada file", "Buka atau drop file dulu.")
            return
        ids = self.by_type.get(plugin.type_name, set())
        if not ids:
            messagebox.showinfo("Kosong", "Tidak ada asset %s di file ini." % plugin.type_name)
            return
        d = filedialog.askdirectory(
            title="Folder berisi file untuk di-import (nama file = nama asset, "
                  "atau nama_pathid)")
        if not d:
            return
        by_name = {}
        for pid in ids:
            by_name.setdefault(self.name_of(pid).lower(), []).append(pid)
        ok = fail = skip = 0
        self.config(cursor="watch")
        try:
            for fn in sorted(os.listdir(d)):
                stem, ext = os.path.splitext(fn)
                if ext.lower() not in plugin.import_exts:
                    continue
                pid = None
                m = re.match(r"^(.*)_(-?\d+)$", stem)
                if m and int(m.group(2)) in ids:
                    pid = int(m.group(2))
                if pid is None:
                    c = by_name.get(stem.lower(), [])
                    if len(c) == 1:
                        pid = c[0]
                    elif len(c) > 1:
                        self.say("Dilewati %s: nama ambigu (%d asset). Pakai nama_pathid."
                                 % (fn, len(c)))
                if pid is None:
                    skip += 1
                    continue
                o = self.all_objs[pid]
                try:
                    new_name, _msg = plugin.import_asset(self, o, os.path.join(d, fn),
                                                         interactive=False)
                    self._after_import(o, new_name)
                    ok += 1
                except Exception as e:
                    fail += 1
                    self.say("Gagal import %s: %s" % (fn, e))
                self.update_idletasks()
        finally:
            self.config(cursor="")
        if ok:
            self._set_dirty(True)
        self.say("Import folder selesai: %d berhasil, %d gagal, %d tidak cocok. "
                 "Jangan lupa Save." % (ok, fail, skip))

    def find_users(self):
        o = self._selected_obj("Mesh")
        if o is None:
            return
        pid = o.path_id
        users = []
        self.config(cursor="watch")
        self.update_idletasks()
        try:
            for p, ob in self.all_objs.items():
                if ob.type.name in ("MeshFilter", "SkinnedMeshRenderer", "MeshCollider"):
                    try:
                        m = self.tt(p).get("m_Mesh")
                        if self._is_ptr(m) and m["m_PathID"] == pid and m["m_FileID"] == 0:
                            users.append(p)
                    except Exception:
                        pass
        finally:
            self.config(cursor="")
        if not users:
            messagebox.showinfo("Pemakai mesh", "Tidak ada MeshFilter/SkinnedMeshRenderer/"
                                "MeshCollider di file ini yang memakai mesh tersebut.")
            return
        self.say("Mesh %d dipakai oleh komponen: %s" % (pid, ", ".join(str(u) for u in users)))
        self.goto_object(users[0])

    # ------------------------------------------------------------ hierarki
    def on_ltab(self, event=None):
        sel = self.lnb.select()
        if self.env is not None and sel == str(self.tab_hier) and not self.hier_ready:
            self.reload_hier()
        if sel == str(self.tab_allfiles):
            self._setup_all_types()
            self.reload_allfiles()

    def build_hierarchy(self):
        self.config(cursor="watch")
        self.update_idletasks()
        go_info, tf_go, tf_father, go_tf, tf_kids = {}, {}, {}, {}, {}
        try:
            for pid, o in self.all_objs.items():
                tn = o.type.name
                if tn == "GameObject":
                    try:
                        t = self.tt(pid)
                        go_info[pid] = (t.get("m_Name", ""), bool(t.get("m_IsActive", True)))
                    except Exception:
                        go_info[pid] = ("(gagal baca)", True)
                elif tn in ("Transform", "RectTransform"):
                    try:
                        t = self.tt(pid)
                        g = t["m_GameObject"]["m_PathID"]
                        tf_go[pid] = g
                        go_tf[g] = pid
                        tf_father[pid] = t["m_Father"]["m_PathID"]
                        tf_kids[pid] = [c["m_PathID"] for c in t.get("m_Children", [])]
                    except Exception:
                        pass
        finally:
            self.config(cursor="")
        children, roots = {}, []
        for g in go_info:
            tfp = go_tf.get(g)
            fa = tf_father.get(tfp, 0) if tfp is not None else 0
            pg = tf_go.get(fa) if fa else None
            if pg is not None and pg in go_info and pg != g:
                children.setdefault(pg, []).append(g)
            else:
                roots.append(g)
        for pg, lst in children.items():
            order = {}
            for i, c in enumerate(tf_kids.get(go_tf.get(pg), [])):
                order[tf_go.get(c)] = i
            lst.sort(key=lambda g: order.get(g, 10 ** 9))
        roots.sort(key=lambda g: str(go_info[g][0]).lower())
        self.go_info, self.go_children, self.go_roots = go_info, children, roots
        self.hier_ready = True

    def _insert_go(self, g, parent, seen):
        if g in seen:
            return
        seen.add(g)
        name, active = self.go_info[g]
        self.gtree.insert(parent, "end", iid=str(g), text=name or "(tanpa nama)",
                          values=(g, "" if active else "nonaktif"))
        for c in self.go_children.get(g, []):
            self._insert_go(c, str(g), seen)

    def reload_hier(self):
        if self.env is None:
            return
        self.cur_item = None
        self.gtree.delete(*self.gtree.get_children())
        self.ctree.delete(*self.ctree.get_children())
        if not self.hier_ready:
            self.build_hierarchy()
        q = self.gsearch.get().strip().lower()
        if q:
            items = sorted((str(v[0]).lower(), g, v) for g, v in self.go_info.items()
                           if q in str(v[0]).lower())
            for _, g, (name, active) in items[:3000]:
                self.gtree.insert("", "end", iid=str(g), text=name or "(tanpa nama)",
                                  values=(g, "" if active else "nonaktif"))
        else:
            seen = set()
            for r in self.go_roots:
                self._insert_go(r, "", seen)

    def on_gtree_select(self, event=None):
        sel = self.gtree.selection()
        if sel:
            self._select_item(int(sel[0]))

    def _select_item(self, pid, comp=None, force=False):
        if pid not in self.all_objs:
            return
        if not force and self.cur_item == pid and comp is None:
            return
        self.cur_item = pid
        self.ctree.delete(*self.ctree.get_children())
        self._fill_components(pid)
        target = comp if comp is not None else pid
        if self.ctree.exists(str(target)):
            self.ctree.selection_set(str(target))
        self.show_object(target)

    def _script_name(self, pid):
        try:
            sp = self.tt(pid).get("m_Script")
            if self._is_ptr(sp) and sp["m_PathID"] in self.all_objs:
                return self.name_of(sp["m_PathID"])
        except Exception:
            pass
        return ""

    def _go_owner_of(self, pid):
        """GameObject pemilik `pid`: dirinya sendiri kalau GameObject, atau lewat
        m_GameObject kalau dia komponen (Transform/MeshFilter/MonoBehaviour/dll).
        None kalau asset ini bukan bagian dari GameObject (Mesh/Material/Texture dll)."""
        o = self.all_objs.get(pid)
        if o is None:
            return None
        if o.type.name == "GameObject":
            return pid
        try:
            t = self.tt(pid)
        except Exception:
            return None
        if isinstance(t, dict):
            g = t.get("m_GameObject")
            if self._is_ptr(g) and g.get("m_FileID", 0) == 0 \
                    and g.get("m_PathID") in self.all_objs:
                return g["m_PathID"]
        return None

    def _update_components_for(self, pid):
        """Perbarui panel Komponen (ctree) untuk asset `pid`, dari tab manapun dia dipilih."""
        owner = self._go_owner_of(pid)
        if owner is None:
            self.ctree.delete(*self.ctree.get_children())
            self._ctree_owner = None
            return
        if owner != self._ctree_owner:
            self.ctree.delete(*self.ctree.get_children())
            self._fill_components(owner)
        if self.ctree.exists(str(pid)):
            self.ctree.selection_set(str(pid))
            self.ctree.see(str(pid))

    def _fill_components(self, g):
        try:
            t = self.tt(g)
        except Exception:
            return
        self._ctree_owner = g
        self.ctree.insert("", "end", iid=str(g), values=("GameObject", g))
        for i, item in enumerate(t.get("m_Component", []) or []):
            ptr = item.get("component", item.get("second")) if isinstance(item, dict) else None
            if not self._is_ptr(ptr):
                continue
            pid = ptr["m_PathID"]
            o = self.all_objs.get(pid)
            if o is None or ptr["m_FileID"] != 0:
                self.ctree.insert("", "end", iid="missing%d" % i,
                                  values=("(tidak ditemukan)", pid))
                continue
            label = o.type.name
            if label == "MonoBehaviour":
                sn = self._script_name(pid)
                if sn:
                    label = "MonoBehaviour (%s)" % sn
            self.ctree.insert("", "end", iid=str(pid), values=(label, pid))

    def on_ctree_select(self, event=None):
        sel = self.ctree.selection()
        if not sel:
            return
        try:
            pid = int(sel[0])
        except ValueError:
            return
        if pid != self.cur_pid:
            self.show_object(pid)

    # ------------------------------------------------ tab "Terkait" (preview gabungan)
    def _rel_insert(self, parent, text, kind, pid, di=None, fid=0, src_pid=None):
        iid = "r%d" % len(self.rel_paths)
        self.reltree.insert(parent, "end", iid=iid, text=text, values=(pid,), open=True)
        self.rel_paths[iid] = (kind, pid, di, fid, src_pid)
        return iid

    def _rel_add_ptr(self, parent, label, ptr, src_pid):
        """Masukkan satu node untuk PPtr `ptr` (dibaca dari objek `src_pid`), lintas file."""
        pid = ptr.get("m_PathID", 0) if isinstance(ptr, dict) else 0
        fid = ptr.get("m_FileID", 0) if isinstance(ptr, dict) else 0
        if not pid:
            return None
        if fid == 0:
            o = self.all_objs.get(pid)
            if o is None:
                return self._rel_insert(parent, "%s #%s (tidak ada di file ini)" % (label, pid),
                                        "missing", pid)
            nm = self.name_of(pid)
            text = "%s: %s  #%d" % (label, nm, pid) if nm else "%s  #%d" % (label, pid)
            return self._rel_insert(parent, text, "obj", pid)
        info = self._ext_info(fid, src_pid)
        if info is None:
            return self._rel_insert(parent, "%s (FileID %s tidak dikenal)" % (label, fid),
                                    "missing", pid)
        path, di = info
        short = path.replace("\\", "/").rsplit("/", 1)[-1] or "?"
        if di is None:
            return self._rel_insert(parent, "%s  [%s] #%s  (file belum dibuka)"
                                    % (label, short, pid), "ext", pid, None, fid, src_pid)
        st = self.docs[di]
        ob = st["all_objs"].get(pid)
        tn2 = ob.type.name if ob is not None else "?"
        nm = self._peek_name(st, pid)
        text = "%s  [%s] %s%s  #%s" % (label, short, tn2, " '%s'" % nm if nm else "", pid)
        return self._rel_insert(parent, text, "ext", pid, di, fid, src_pid)

    def _rel_add_material(self, parent, mptr, src_pid):
        mit = self._rel_add_ptr(parent, "Material", mptr, src_pid)
        if mit is None or mptr.get("m_FileID", 0) != 0:
            return
        mpid = mptr["m_PathID"]
        if mpid not in self.all_objs:
            return
        try:
            mt = self.tt(mpid)
        except Exception:
            return
        if not isinstance(mt, dict):
            return
        sp = mt.get("m_SavedProperties") or {}
        texenvs = sp.get("m_TexEnvs") or []
        if isinstance(texenvs, dict):
            items = list(texenvs.items())
        else:
            items = [(d.get("first", "tex"), d.get("second", d)) for d in texenvs
                     if isinstance(d, dict)]
        for slot, tv in items:
            tp = tv.get("m_Texture") if isinstance(tv, dict) else None
            if self._is_ptr(tp) and tp.get("m_PathID", 0):
                self._rel_add_ptr(mit, "Texture (%s)" % slot, tp, mpid)

    def _rel_add_gameobject(self, g):
        nm = self.name_of(g) or "(tanpa nama)"
        root = self._rel_insert("", "GameObject: %s  #%d" % (nm, g), "obj", g)
        for pid, tn in self._components_of(g):
            if tn in ("Transform", "RectTransform"):
                continue
            label = tn
            if tn == "MonoBehaviour":
                sn = self._script_name(pid)
                if sn:
                    label = "MonoBehaviour (%s)" % sn
            cit = self._rel_insert(root, "%s  #%d" % (label, pid), "obj", pid)
            try:
                ct = self.tt(pid)
            except Exception:
                ct = None
            if not isinstance(ct, dict):
                continue
            mp = ct.get("m_Mesh")
            if self._is_ptr(mp) and mp.get("m_PathID", 0):
                self._rel_add_ptr(cit, "Mesh", mp, pid)
            mats = ct.get("m_Materials")
            if isinstance(mats, list):
                for mptr in mats:
                    if self._is_ptr(mptr) and mptr.get("m_PathID", 0):
                        self._rel_add_material(cit, mptr, pid)

    def _components_of(self, g):
        out = []
        try:
            t = self.tt(g)
        except Exception:
            return out
        for item in t.get("m_Component", []) or []:
            ptr = item.get("component", item.get("second")) if isinstance(item, dict) else None
            if self._is_ptr(ptr) and ptr.get("m_FileID", 0) == 0 \
                    and ptr.get("m_PathID") in self.all_objs:
                pid = ptr["m_PathID"]
                out.append((pid, self.all_objs[pid].type.name))
        return out

    def refresh_related(self, pid):
        """Bangun ulang tab Terkait: rantai GameObject -> komponen -> Mesh -> Material ->
        Texture untuk `pid`, supaya semua file yang berhubungan bisa dilihat berbarengan."""
        self.reltree.delete(*self.reltree.get_children())
        self.rel_paths = {}
        if pid is None or pid not in self.all_objs:
            return
        owner = self._go_owner_of(pid)
        if owner is not None:
            self._rel_add_gameobject(owner)
            return
        o = self.all_objs[pid]
        nm = self.name_of(pid)
        root = self._rel_insert("", "%s: %s  #%d" % (o.type.name, nm or "(tanpa nama)", pid),
                                "obj", pid)
        if o.type.name == "Material":
            self._rel_add_material_textures_only(root, pid)

    def _rel_add_material_textures_only(self, parent, mpid):
        try:
            mt = self.tt(mpid)
        except Exception:
            return
        if not isinstance(mt, dict):
            return
        sp = mt.get("m_SavedProperties") or {}
        texenvs = sp.get("m_TexEnvs") or []
        items = list(texenvs.items()) if isinstance(texenvs, dict) else \
            [(d.get("first", "tex"), d.get("second", d)) for d in texenvs
             if isinstance(d, dict)]
        for slot, tv in items:
            tp = tv.get("m_Texture") if isinstance(tv, dict) else None
            if self._is_ptr(tp) and tp.get("m_PathID", 0):
                self._rel_add_ptr(parent, "Texture (%s)" % slot, tp, mpid)

    def on_reltree_open(self, event=None):
        sel = self.reltree.selection()
        if not sel:
            return
        info = self.rel_paths.get(sel[0])
        if not info:
            return
        kind, pid, di, fid, src_pid = info
        if kind == "obj":
            self.goto_object(pid)
        elif kind == "ext":
            if di is not None:
                self._select_doc(di)
                if pid in self.all_objs:
                    self.goto_object(pid)
            else:
                self._jump_external(fid, pid, src_pid)
        else:
            messagebox.showinfo("Terkait", "Asset ini tidak ditemukan / belum terbuka.")

    # --------------------------------------------------------- editor field
    def _fmt(self, v):
        if isinstance(v, bool):
            return "true" if v else "false"
        if isinstance(v, float):
            return repr(v)
        if isinstance(v, str):
            s = v.replace("\r", "\\r").replace("\n", "\\n")
            return s if len(s) <= 300 else s[:300] + "..."
        return str(v)

    def _ptr_text(self, v):
        pid = v.get("m_PathID", 0)
        fid = v.get("m_FileID", 0)
        if pid == 0:
            return "null"
        if fid != 0:
            info = self._ext_info(fid)
            if info is None:
                return "file lain #%s, path_id %s" % (fid, pid)
            path, di = info
            short = path.replace("\\", "/").rsplit("/", 1)[-1] or "?"
            if di is None:
                return "-> [%s] #%s (file belum dibuka)" % (short, pid)
            st = self.docs[di]
            ob = st["all_objs"].get(pid)
            if ob is None:
                return "-> [%s] #%s (objek tidak ada)" % (short, pid)
            nm = self._peek_name(st, pid)
            return "-> [%s] %s%s #%s" % (short, ob.type.name, " '%s'" % nm if nm else "", pid)
        o = self.all_objs.get(pid)
        if o is None:
            return "path_id %s (tidak ditemukan)" % pid
        nm = self.name_of(pid)
        if nm:
            return "-> %s '%s' #%d" % (o.type.name, nm, pid)
        return "-> %s #%d" % (o.type.name, pid)

    def _summary(self, v):
        if isinstance(v, dict):
            if self._is_ptr(v):
                return self._ptr_text(v)
            if 0 < len(v) <= 4 and all(isinstance(x, (int, float, str)) for x in v.values()):
                return ", ".join("%s=%s" % (k, self._fmt(x)) for k, x in v.items())
            return "{%d}" % len(v)
        if isinstance(v, (list, tuple)):
            return "[%d]" % len(v)
        return self._fmt(v)

    def _add_children(self, parent, container, path):
        cap = 200
        n = len(container)
        if isinstance(container, dict):
            for i, (k, v) in enumerate(container.items()):
                if i >= cap:
                    break
                self._add_node(parent, k, v, path + (k,))
        else:
            for i in range(min(n, cap)):
                self._add_node(parent, i, container[i], path + (i,))
        if n > cap:
            self.props.insert(parent, "end", text="...",
                              values=("(%d item lagi tidak ditampilkan)" % (n - cap), ""))

    def _add_node(self, parent, key, v, path):
        label = key if isinstance(key, str) else "[%d]" % key
        if isinstance(v, dict):
            iid = self.props.insert(parent, "end", text=label,
                                    values=(self._summary(v),
                                            "PPtr" if self._is_ptr(v) else "dict"))
            self.prop_paths[iid] = path
            self._add_children(iid, v, path)
        elif isinstance(v, (list, tuple)):
            iid = self.props.insert(parent, "end", text=label, values=(self._summary(v), "list"))
            self.prop_paths[iid] = path
            self._add_children(iid, v, path)
        elif isinstance(v, (bytes, bytearray)):
            iid = self.props.insert(parent, "end", text=label,
                                    values=("<bytes %d>" % len(v), "bytes"))
            self.prop_paths[iid] = path
        else:
            iid = self.props.insert(parent, "end", text=label,
                                    values=(self._fmt(v), type(v).__name__))
            self.prop_paths[iid] = path

    def show_object(self, pid, keep=False, select=None):
        open_paths = set()
        if keep and pid == self.cur_pid:
            for iid, p in self.prop_paths.items():
                try:
                    if self.props.item(iid, "open"):
                        open_paths.add(p)
                except tk.TclError:
                    pass
        self.props.delete(*self.props.get_children())
        self.prop_paths = {}
        self.cur_pid = pid
        o = self.all_objs.get(pid)
        if o is None:
            self.lbl_obj.config(text="(objek tidak ada di file ini)")
            return
        try:
            t = self.tt(pid)
        except Exception as e:
            self.lbl_obj.config(text="%s  [path_id %d]  - gagal baca: %s"
                                % (o.type.name, pid, str(e)[:150]))
            return
        nm = t.get("m_Name", "") if isinstance(t, dict) else ""
        extra = ""
        if o.type.name == "Texture2D" and isinstance(t, dict):
            extra = "   (%s, %sx%s)" % (tex_format_name(t.get("m_TextureFormat")),
                                        t.get("m_Width", "?"), t.get("m_Height", "?"))
        self.lbl_obj.config(text="%s  [path_id %d]  %s%s" % (o.type.name, pid, nm, extra))
        if isinstance(t, dict):
            self._add_children("", t, ())
        self._update_components_for(pid)
        self.refresh_related(pid)
        if self.preview is not None and not keep:
            self.preview.set_object(pid)
        if open_paths or select is not None:
            sel = tuple(select) if select is not None else None
            if sel is not None:
                for i in range(len(sel)):
                    open_paths.add(sel[:i])
            target = None
            for iid, p in self.prop_paths.items():
                if p in open_paths:
                    self.props.item(iid, open=True)
                if sel is not None and p == sel:
                    target = iid
            if target:
                self.props.selection_set(target)
                self.props.see(target)

    def expand_all(self, state=True):
        def rec(item):
            for c in self.props.get_children(item):
                self.props.item(c, open=state)
                rec(c)
        rec("")

    @staticmethod
    def _value_at(tree, path):
        cur = tree
        for k in path:
            cur = cur[k]
        return cur

    @staticmethod
    def _coerce(old, s):
        if isinstance(old, int):
            s = s.strip()
            try:
                return int(s)
            except ValueError:
                return int(s, 0)
        if isinstance(old, float):
            return float(s.strip().replace(",", "."))
        return s

    def edit_prop(self, event=None):
        if self.cur_pid is None:
            return
        if event is not None:
            iid = self.props.identify_row(event.y)
            if not iid:
                return
            self.props.selection_set(iid)
        else:
            sel = self.props.selection()
            if not sel:
                messagebox.showinfo("Pilih field", "Klik dulu baris field yang mau diedit.")
                return
            iid = sel[0]
        path = self.prop_paths.get(iid)
        if not path:
            return
        pid = self.cur_pid
        try:
            tree = self.tt(pid)
            parent = self._value_at(tree, path[:-1])
            key = path[-1]
            old = parent[key]
        except Exception as e:
            messagebox.showerror("Edit gagal", str(e))
            return
        if isinstance(old, (dict, list, tuple, bytes, bytearray)) or old is None:
            return
        if isinstance(old, bool):
            new = not old
        else:
            s = simpledialog.askstring("Edit nilai",
                                       "%s  (%s)" % (self.props.item(iid, "text"),
                                                     type(old).__name__),
                                       initialvalue=str(old), parent=self)
            if s is None:
                return
            try:
                new = self._coerce(old, s)
            except ValueError:
                messagebox.showerror("Nilai salah", "Harus berupa %s." % type(old).__name__)
                return
        parent[key] = new
        try:
            self.all_objs[pid].save_typetree(tree)
        except Exception as e:
            parent[key] = old
            messagebox.showerror("Edit gagal", "Nilai ditolak saat disimpan:\n%s" % e)
            self.say("GAGAL edit: %s" % e)
            return
        self._set_dirty(True)
        self.props.set(iid, "value", self._fmt(new))
        p = self.props.parent(iid)
        while p:
            pp = self.prop_paths.get(p)
            if pp is not None:
                try:
                    self.props.set(p, "value", self._summary(self._value_at(tree, pp)))
                except Exception:
                    pass
            p = self.props.parent(p)
        self._after_edit(pid, tree)
        self.say("Diedit: %s #%d  %s = %s  (Save untuk menyimpan ke file)"
                 % (self.all_objs[pid].type.name, pid,
                    ".".join(str(x) for x in path), self._fmt(new)))

    def _after_edit(self, pid, tree):
        self.names.pop(pid, None)
        tn = self.all_objs[pid].type.name
        nm = tree.get("m_Name", "") if isinstance(tree, dict) else ""
        if self.atree.exists(str(pid)):
            self.atree.set(str(pid), "name", nm)
        if tn == "GameObject":
            act = bool(tree.get("m_IsActive", True))
            if pid in self.go_info:
                self.go_info[pid] = (nm, act)
            if self.gtree.exists(str(pid)):
                self.gtree.item(str(pid), text=nm or "(tanpa nama)")
                self.gtree.set(str(pid), "info", "" if act else "nonaktif")
        elif tn in ("Transform", "RectTransform"):
            self.hier_ready = False   # hierarki dibangun ulang saat tab dibuka lagi

    # ------------------------------------------------------------- ARRAY
    def _array_context(self):
        """Cari list terdalam dari baris terpilih -> (list, index/None, path_list)."""
        if self.cur_pid is None:
            return None
        sel = self.props.selection()
        if not sel:
            return None
        path = self.prop_paths.get(sel[0])
        if path is None:
            return None
        try:
            t = self.tt(self.cur_pid)
        except Exception:
            return None
        for n in range(len(path), -1, -1):
            try:
                v = self._value_at(t, path[:n])
            except Exception:
                continue
            if isinstance(v, list):
                idx = path[n] if n < len(path) and isinstance(path[n], int) else None
                return v, idx, path[:n]
        return None

    def _need_array(self):
        ctx = self._array_context()
        if ctx is None:
            messagebox.showinfo("Array", "Pilih dulu baris array (list) atau salah satu "
                                "elemennya ([0], [1], ...).")
        return ctx

    def _mutate(self, lst, fn, new_sel, msg):
        pid = self.cur_pid
        tree = self.tt(pid)
        snap = copy.deepcopy(lst)
        try:
            fn(lst)
            self.all_objs[pid].save_typetree(tree)
        except Exception as e:
            lst[:] = snap
            messagebox.showerror("Edit array gagal", str(e))
            self.say("GAGAL edit array: %s" % e)
            return
        self._set_dirty(True)
        self._after_edit(pid, tree)
        self.show_object(pid, keep=True, select=new_sel)
        self.say(msg + "  (Save untuk menyimpan ke file)")

    def add_item(self):
        ctx = self._need_array()
        if ctx is None:
            return
        lst, idx, lpath = ctx
        if lst:
            src = lst[idx] if idx is not None else lst[-1]
            new = copy.deepcopy(src)
            if isinstance(src, (str, int, float)) and not isinstance(src, bool):
                s = simpledialog.askstring("Item baru", "Nilai item baru (%s):"
                                           % type(src).__name__,
                                           initialvalue=str(src), parent=self)
                if s is None:
                    return
                try:
                    new = self._coerce(src, s)
                except ValueError:
                    messagebox.showerror("Nilai salah", "Harus berupa %s." % type(src).__name__)
                    return
            pos = idx + 1 if idx is not None else len(lst)
        else:
            dlg = NewValueDialog(self)
            if dlg.result is None:
                return
            new = dlg.result[0]
            pos = 0
        self._mutate(lst, lambda L: L.insert(pos, new), tuple(lpath) + (pos,),
                     "Array %s: item ditambahkan di [%d]"
                     % (".".join(str(x) for x in lpath) or "(root)", pos))

    def dup_item(self):
        ctx = self._need_array()
        if ctx is None:
            return
        lst, idx, lpath = ctx
        if idx is None:
            messagebox.showinfo("Duplikat", "Pilih elemen ([n]) yang mau diduplikat.")
            return
        item = copy.deepcopy(lst[idx])
        self._mutate(lst, lambda L: L.insert(idx + 1, item), tuple(lpath) + (idx + 1,),
                     "Item [%d] diduplikat jadi [%d]" % (idx, idx + 1))

    def del_item(self):
        ctx = self._need_array()
        if ctx is None:
            return
        lst, idx, lpath = ctx
        if idx is None:
            messagebox.showinfo("Hapus", "Pilih elemen ([n]) yang mau dihapus.")
            return
        if not messagebox.askyesno("Hapus item", "Hapus item [%d] dari array?" % idx):
            return
        sel_idx = min(idx, len(lst) - 2)
        new_sel = tuple(lpath) + ((sel_idx,) if sel_idx >= 0 else ())
        self._mutate(lst, lambda L: L.pop(idx), new_sel, "Item [%d] dihapus" % idx)

    def move_item(self, d):
        ctx = self._need_array()
        if ctx is None:
            return
        lst, idx, lpath = ctx
        if idx is None:
            messagebox.showinfo("Geser", "Pilih elemen ([n]) yang mau digeser.")
            return
        j = idx + d
        if j < 0 or j >= len(lst):
            return

        def swap(L):
            L[idx], L[j] = L[j], L[idx]
        self._mutate(lst, swap, tuple(lpath) + (j,), "Item [%d] dipindah ke [%d]" % (idx, j))

    # --------------------------------------------------------- navigasi PPtr
    def follow_ptr(self):
        sel = self.props.selection()
        if not sel or self.cur_pid is None:
            messagebox.showinfo("PPtr", "Pilih dulu baris PPtr (yang nilainya diawali '->').")
            return
        path = self.prop_paths.get(sel[0])
        if not path:
            return
        try:
            t = self.tt(self.cur_pid)
        except Exception:
            return
        for n in range(len(path), 0, -1):
            try:
                v = self._value_at(t, path[:n])
            except Exception:
                continue
            if self._is_ptr(v):
                tpid, fid = v["m_PathID"], v["m_FileID"]
                if tpid == 0:
                    messagebox.showinfo("PPtr", "Referensi ini kosong (null).")
                    return
                if fid != 0:
                    self._jump_external(fid, tpid)
                    return
                if tpid not in self.all_objs:
                    messagebox.showinfo("PPtr", "Objek tujuan tidak ada di file ini.")
                    return
                self.goto_object(tpid)
                return
        messagebox.showinfo("PPtr", "Pilih baris PPtr (yang nilainya diawali '->').")

    def goto_object(self, pid, push=True):
        o = self.all_objs.get(pid)
        if o is None:
            return
        if push and self.cur_pid is not None and self.cur_pid != pid:
            self.history.append(self.cur_pid)
        go = None
        if o.type.name == "GameObject":
            go = pid
        else:
            try:
                g = self.tt(pid).get("m_GameObject")
                if self._is_ptr(g) and g["m_PathID"] in self.all_objs:
                    go = g["m_PathID"]
            except Exception:
                pass
        if go is not None:
            self.lnb.select(self.tab_hier)
            if not self.hier_ready or self.gsearch.get():
                self.gsearch.set("")
                self.reload_hier()
            if self.gtree.exists(str(go)):
                self.gtree.selection_set(str(go))
                self.gtree.see(str(go))
            self._select_item(go, comp=(pid if pid != go else None), force=True)
        else:
            self.lnb.select(self.tab_assets)
            self.search.set("")
            self.type_filter.set("Semua tipe")
            self.reload_assets()
            if self.atree.exists(str(pid)):
                self.atree.selection_set(str(pid))
                self.atree.see(str(pid))
            self.show_object(pid)

    def go_back(self):
        while self.history:
            pid = self.history.pop()
            if pid in self.all_objs:
                self.goto_object(pid, push=False)
                return
        while self.xhistory:
            dp, pid = self.xhistory.pop()
            di = self._find_doc_by_path(dp) if dp else None
            if di is None:
                continue
            self._select_doc(di)
            if pid in self.all_objs:
                self.goto_object(pid, push=False)
            return

    # ------------------------------------------- multi-file: dependency & pencarian
    OPEN_EXTS = (".assets", ".bundle", ".unity3d", ".assetbundle")

    @staticmethod
    def _sfiles_of(all_objs):
        seen = {}
        for o in all_objs.values():
            sf = getattr(o, "assets_file", None)
            if sf is not None and id(sf) not in seen:
                seen[id(sf)] = sf
        return list(seen.values())

    def _peek_name(self, st, pid):
        names = st["names"]
        if pid in names:
            return names[pid]
        nm = ""
        t = st["tt_cache"].get(pid)
        if isinstance(t, dict):
            nm = t.get("m_Name", "") or ""
        else:
            o = st["all_objs"].get(pid)
            pk = getattr(o, "peek_name", None) if o is not None else None
            if pk:
                try:
                    nm = pk() or ""
                except Exception:
                    nm = ""
        names[pid] = nm
        return nm

    def _find_doc_by_path(self, p):
        key = os.path.normcase(os.path.abspath(p))
        for i, d in enumerate(self.docs):
            if d["path"] and os.path.normcase(os.path.abspath(d["path"])) == key:
                return i
        return None

    def _resolve_ext(self, ext_path):
        """Cari tab yang cocok dengan path dependency (nama file atau nama CAB)."""
        p = str(ext_path or "").replace("\\", "/").lower()
        base = p.rsplit("/", 1)[-1]
        if not base:
            return None
        for i, d in enumerate(self.docs):
            if d["path"] and os.path.basename(d["path"]).lower() == base:
                return i
        for i, d in enumerate(self.docs):
            for sf in d["sfiles"]:
                nm = str(getattr(sf, "name", "") or "").lower()
                if nm and nm == base:
                    return i
        return None

    @staticmethod
    def _find_on_disk(ext_path, doc_path):
        p = str(ext_path or "").replace("\\", "/")
        if not p or p.lower().startswith("archive:") or not doc_path:
            return None
        base = p.rsplit("/", 1)[-1]
        if not base:
            return None
        folder = os.path.dirname(os.path.abspath(doc_path))
        for cand in (os.path.join(folder, p), os.path.join(folder, base)):
            if os.path.isfile(cand):
                return cand
        try:
            for fn in os.listdir(folder):
                if fn.lower() == base.lower() and os.path.isfile(os.path.join(folder, fn)):
                    return os.path.join(folder, fn)
        except OSError:
            pass
        return None

    def _ext_info(self, fid, src_pid=None):
        o = self.all_objs.get(self.cur_pid if src_pid is None else src_pid)
        sf = getattr(o, "assets_file", None) if o is not None else None
        exts = list(getattr(sf, "externals", None) or [])
        if not (1 <= fid <= len(exts)):
            return None
        path = str(getattr(exts[fid - 1], "path", "") or "")
        return path, self._resolve_ext(path)

    def _jump_external(self, fid, pid, src_pid=None):
        info = self._ext_info(fid, src_pid)
        if info is None:
            messagebox.showinfo("PPtr", "FileID %d tidak ada di daftar dependency file ini."
                                % fid)
            return
        path, di = info
        origin = (self.path, self.cur_pid)
        if di is None:
            disk = self._find_on_disk(path, self.path)
            if disk and messagebox.askyesno(
                    "Buka dependency", "File '%s' belum terbuka. Buka sekarang?" % disk):
                if not self._load(disk):
                    return
                di = self.cur_doc
            else:
                messagebox.showinfo(
                    "PPtr", "File dependency belum terbuka dan tidak ditemukan otomatis.\n\n"
                            "Path: %s\n\nBuka file-nya (Open / drag & drop) lalu ikuti "
                            "PPtr lagi, atau cek View > Dependencies." % path)
                return
        self.xhistory.append(origin)
        self._select_doc(di)
        if pid not in self.all_objs:
            messagebox.showinfo("PPtr", "Objek #%s tidak ada di file tujuan." % pid)
            return
        self.goto_object(pid)

    def open_folder(self):
        d = filedialog.askdirectory(title="Pilih folder berisi file Unity "
                                          "(.assets / .bundle / level0 / dll)")
        if not d:
            return
        files = []
        for fn in sorted(os.listdir(d)):
            full = os.path.join(d, fn)
            if not os.path.isfile(full) or fn.startswith("."):
                continue
            ext = os.path.splitext(fn)[1].lower()
            if ext in self.OPEN_EXTS or ext == "":
                files.append(full)
        if not files:
            messagebox.showinfo("Folder kosong", "Tidak ada file Unity (.assets/.bundle/"
                                ".unity3d/tanpa ekstensi) di folder itu.")
            return
        if len(files) > 12 and not messagebox.askyesno(
                "Buka banyak file", "Akan mencoba membuka %d file. Lanjut?" % len(files)):
            return
        start = len(self.docs)
        ok = 0
        for f in files:
            if self._load(f, quiet=True):
                ok += 1
        if len(self.docs) > start:
            self._select_doc(start)
        self.say("Open folder selesai: %d dari %d file terbuka." % (ok, len(files)))

    def open_missing_deps(self, silent=False):
        """Buka semua dependency file aktif yang belum terbuka dan ketemu di folder yang sama."""
        if self.env is None:
            if not silent:
                messagebox.showinfo("Belum ada file", "Buka atau drop file dulu.")
            return 0
        back, base_path = self.cur_doc, self.path
        todo = []
        for sf in self.sfiles:
            for ext in list(getattr(sf, "externals", None) or []):
                path = str(getattr(ext, "path", "") or "")
                if self._resolve_ext(path) is None:
                    disk = self._find_on_disk(path, base_path)
                    if disk and disk not in todo:
                        todo.append(disk)
        n = 0
        for f in todo:
            if self._load(f, quiet=True):
                n += 1
        if 0 <= back < len(self.docs):
            self._select_doc(back)
        self.say("Dependency dibuka otomatis: %d file%s." % (
            n, "" if todo else " (tidak ada yang ditemukan di folder yang sama)"))
        return n

    def search_all(self):
        if not self.docs:
            messagebox.showinfo("Belum ada file", "Buka atau drop file dulu.")
            return
        self._stash()
        w = tk.Toplevel(self)
        w.title("Cari di semua file terbuka")
        w.geometry("820x480")
        w.transient(self)
        top = ttk.Frame(w, padding=8)
        top.pack(fill="x")
        qv = tk.StringVar()
        ttk.Label(top, text="Cari:").pack(side="left")
        ent = ttk.Entry(top, textvariable=qv, width=28)
        ent.pack(side="left", padx=(4, 10))
        types = sorted({o.type.name for d in self.docs for o in d["all_objs"].values()})
        ttk.Label(top, text="Tipe:").pack(side="left")
        cmb = ttk.Combobox(top, values=["Semua tipe"] + types, state="readonly", width=20)
        cmb.current(0)
        cmb.pack(side="left", padx=(4, 10))
        cols = ("file", "name", "type", "pid")
        fr = ttk.Frame(w)
        fr.pack(fill="both", expand=True, padx=8, pady=(0, 4))
        tv = ttk.Treeview(fr, columns=cols, show="headings", selectmode="browse")
        for c, t, wd in (("file", "File", 180), ("name", "Name", 220),
                         ("type", "Type", 110), ("pid", "Path ID", 120)):
            tv.heading(c, text=t)
            tv.column(c, width=wd, anchor="w")
        sb = ttk.Scrollbar(fr, orient="vertical", command=tv.yview)
        tv.configure(yscrollcommand=sb.set)
        tv.pack(side="left", fill="both", expand=True)
        sb.pack(side="left", fill="y")
        info = tk.StringVar(value="Ketik kata kunci / pilih tipe lalu Enter. "
                                  "Klik dua kali hasil untuk membukanya.")
        ttk.Label(w, textvariable=info, padding=(8, 0, 8, 6)).pack(fill="x")

        def run(*_):
            q = qv.get().strip().lower()
            tf = cmb.get()
            tv.delete(*tv.get_children())
            if not q and tf == "Semua tipe":
                info.set("Isi kata kunci atau pilih tipe dulu.")
                return
            w.config(cursor="watch")
            w.update_idletasks()
            n = 0
            cap = 3000
            try:
                for di, d in enumerate(self.docs):
                    fn = os.path.basename(d["path"] or "")
                    for pid, o in d["all_objs"].items():
                        tn = o.type.name
                        if tf != "Semua tipe" and tn != tf:
                            continue
                        nm = self._peek_name(d, pid)
                        if q and q not in nm.lower() and q not in tn.lower() \
                                and q not in str(pid):
                            continue
                        tv.insert("", "end", iid="%d:%d" % (di, pid),
                                  values=(fn, nm, tn, pid))
                        n += 1
                        if n >= cap:
                            break
                    if n >= cap:
                        break
            finally:
                w.config(cursor="")
            info.set("%d hasil%s." % (n, " (dipotong 3000, persempit pencarian)"
                                      if n >= cap else ""))

        def go(_e=None):
            sel = tv.selection()
            if not sel:
                return
            di, pid = (int(x) for x in sel[0].split(":"))
            if di >= len(self.docs):
                return
            self._select_doc(di)
            self.goto_object(pid)

        ent.bind("<Return>", run)
        cmb.bind("<<ComboboxSelected>>", run)
        ttk.Button(top, text="Cari", command=run).pack(side="left")
        tv.bind("<Double-1>", go)
        ent.focus_set()

    # ---- dialog Dependencies
    @staticmethod
    def _add_external(sf, path):
        exts = sf.externals
        if exts:
            new = copy.copy(exts[-1])
        else:
            from UnityPy.files.SerializedFile import FileIdentifier
            try:
                new = FileIdentifier(sf.header)
            except TypeError:
                new = FileIdentifier()
        new.path = path
        g = getattr(new, "guid", None)
        if isinstance(g, (bytes, bytearray)):
            new.guid = bytes(len(g))
        exts.append(new)

    def _path_suggestions(self):
        out = []
        for d in self.docs:
            if d["path"]:
                out.append(os.path.basename(d["path"]))
            is_bundle = d["env"] is not None and "Bundle" in type(d["env"].file).__name__
            for sf in d["sfiles"]:
                nm = getattr(sf, "name", "") or ""
                if nm and is_bundle:
                    out.append("archive:/%s/%s" % (nm, nm))
        seen, res = set(), []
        for x in out:
            if x not in seen:
                seen.add(x)
                res.append(x)
        return res

    def deps_dialog(self):
        if self.env is None or not self.sfiles:
            messagebox.showinfo("Dependencies", "Tidak ada file serialized yang bisa dibaca.")
            return
        back = self.cur_doc
        sfs = list(self.sfiles)
        w = tk.Toplevel(self)
        w.title("Dependencies - %s" % os.path.basename(self.path))
        w.geometry("880x440")
        w.transient(self)
        top = ttk.Frame(w, padding=(8, 8, 8, 2))
        top.pack(fill="x")
        ttk.Label(top, text="File serialized:").pack(side="left")
        labels = ["%d: %s" % (i, getattr(sf, "name", "") or "(tanpa nama)")
                  for i, sf in enumerate(sfs)]
        cmb = ttk.Combobox(top, values=labels, state="readonly", width=52)
        cmb.current(0)
        cmb.pack(side="left", padx=6)
        ttk.Label(w, text="FileID di PPtr: 0 = file ini, n = baris ke-n di bawah. "
                          "Mengubah urutan/menghapus baris bisa merusak referensi.",
                  foreground="#777777", padding=(8, 0, 8, 4)).pack(anchor="w")
        fr = ttk.Frame(w)
        fr.pack(fill="both", expand=True, padx=8)
        cols = ("idx", "path", "type", "guid", "open")
        tv = ttk.Treeview(fr, columns=cols, show="headings", selectmode="browse")
        for c, t, wd in (("idx", "FileID", 55), ("path", "Path", 330), ("type", "Tipe", 50),
                         ("guid", "GUID", 170), ("open", "Terbuka sebagai", 170)):
            tv.heading(c, text=t)
            tv.column(c, width=wd, anchor="w")
        sb = ttk.Scrollbar(fr, orient="vertical", command=tv.yview)
        tv.configure(yscrollcommand=sb.set)
        tv.pack(side="left", fill="both", expand=True)
        sb.pack(side="left", fill="y")

        def cur_sf():
            return sfs[max(cmb.current(), 0)]

        def refresh():
            tv.delete(*tv.get_children())
            for i, ext in enumerate(list(getattr(cur_sf(), "externals", None) or []), 1):
                path = str(getattr(ext, "path", "") or "")
                di = self._resolve_ext(path)
                opened = os.path.basename(self.docs[di]["path"]) if di is not None else "-"
                tv.insert("", "end", iid=str(i),
                          values=(i, path, getattr(ext, "type", ""),
                                  str(getattr(ext, "guid", "") or "")[:36], opened))

        def selected():
            s = tv.selection()
            return int(s[0]) if s else None

        def regrab():
            try:
                w.grab_set()
            except tk.TclError:
                pass

        def changed(msg):
            if self.cur_doc != back and 0 <= back < len(self.docs):
                self._select_doc(back)
            self._set_dirty(True)
            refresh()
            if self.cur_pid is not None and self.cur_pid in self.all_objs:
                self.show_object(self.cur_pid, keep=True)
            self.say(msg + "  (Save untuk menyimpan ke file)")

        def add():
            dlg = PathDialog(w, "Tambah dependency", "", self._path_suggestions())
            regrab()
            if dlg.result is None:
                return
            try:
                self._add_external(cur_sf(), dlg.result)
            except Exception as e:
                messagebox.showerror("Tambah gagal", str(e), parent=w)
                return
            changed("Dependency ditambahkan: FileID %d = %s"
                    % (len(cur_sf().externals), dlg.result))

        def edit(_e=None):
            i = selected()
            if i is None:
                messagebox.showinfo("Pilih baris", "Pilih dulu dependency yang mau diganti.",
                                    parent=w)
                return
            ext = cur_sf().externals[i - 1]
            dlg = PathDialog(w, "Ganti dependency #%d" % i,
                             str(getattr(ext, "path", "") or ""), self._path_suggestions())
            regrab()
            if dlg.result is None:
                return
            ext.path = dlg.result
            changed("Dependency #%d diganti menjadi %s" % (i, dlg.result))

        def remove():
            i = selected()
            if i is None:
                messagebox.showinfo("Pilih baris", "Pilih dulu dependency yang mau dihapus.",
                                    parent=w)
                return
            n = len(cur_sf().externals)
            warn = "Hapus dependency #%d?" % i
            if i < n:
                warn += ("\n\nBaris sesudahnya akan bergeser, jadi PPtr dengan FileID > %d "
                         "bisa menunjuk ke file yang salah." % i)
            if not messagebox.askyesno("Hapus dependency", warn, parent=w):
                return
            del cur_sf().externals[i - 1]
            changed("Dependency #%d dihapus" % i)

        def open_tab():
            i = selected()
            if i is None:
                return
            di = self._resolve_ext(str(getattr(cur_sf().externals[i - 1], "path", "") or ""))
            if di is None:
                messagebox.showinfo("Belum terbuka", "File ini belum terbuka. Pakai "
                                    "'Buka yang belum terbuka'.", parent=w)
                return
            w.destroy()
            self._select_doc(di)

        def open_missing():
            self.open_missing_deps()
            refresh()
            regrab()

        bf = ttk.Frame(w, padding=8)
        bf.pack(fill="x")
        ttk.Button(bf, text="Tambah...", command=add).pack(side="left")
        ttk.Button(bf, text="Ganti...", command=edit).pack(side="left", padx=(6, 0))
        ttk.Button(bf, text="Hapus", command=remove).pack(side="left", padx=(6, 0))
        ttk.Button(bf, text="Buka tab-nya", command=open_tab).pack(side="left", padx=(16, 0))
        ttk.Button(bf, text="Buka yang belum terbuka", command=open_missing
                   ).pack(side="left", padx=(6, 0))
        ttk.Button(bf, text="Tutup", command=w.destroy).pack(side="right")
        tv.bind("<Double-1>", edit)
        cmb.bind("<<ComboboxSelected>>", lambda e: refresh())
        refresh()
        w.grab_set()

    # ----------------------------------------------------------------- Save
    def _write(self, out):
        data = self.env.file.save()
        with open(out, "wb") as f:
            f.write(data)

    def save(self):
        if self.env is None:
            return False
        if not self.dirty and not messagebox.askyesno("Save",
                                                      "Belum ada perubahan. Tetap simpan?"):
            return False
        bak = self.path + ".bak"
        try:
            if not os.path.exists(bak):
                shutil.copy2(self.path, bak)
                self.say("Backup dibuat: %s" % bak)
            self._write(self.path)
        except Exception as e:
            messagebox.showerror("Save gagal", str(e))
            self.say("GAGAL save: %s" % e)
            return False
        self._set_dirty(False)
        self.say("Tersimpan: %s" % self.path)
        return True

    def save_all(self):
        self._stash()
        todo = [i for i, d in enumerate(self.docs) if d["dirty"]]
        if not todo:
            self.say("Tidak ada file yang berubah.")
            return True
        back = self.cur_doc
        ok = True
        for i in todo:
            self._select_doc(i)
            if not self.save():
                ok = False
        self._select_doc(back)
        return ok

    def save_as(self):
        if self.env is None:
            return False
        p = filedialog.asksaveasfilename(title="Simpan sebagai",
                                         initialfile=os.path.basename(self.path))
        if not p:
            return False
        try:
            self._write(p)
        except Exception as e:
            messagebox.showerror("Save gagal", str(e))
            self.say("GAGAL save: %s" % e)
            return False
        self.say("Tersimpan: %s" % p)
        return True

    def confirm_discard(self):
        if not self.dirty:
            return True
        r = messagebox.askyesnocancel(
            "Perubahan belum disimpan",
            "Simpan perubahan di %s dulu?" % os.path.basename(self.path or ""))
        if r is None:
            return False
        if r:
            return self.save()
        return True

    def on_close(self):
        self._stash()
        for i in range(len(self.docs)):
            self._stash()
            if self.docs[i]["dirty"]:
                self._select_doc(i)
                if not self.confirm_discard():
                    return
        self.destroy()


if __name__ == "__main__":
    App().mainloop()