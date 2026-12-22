"""Photoreal profile pictures (Blender Cycles): glass neon tubes over a glossy floor.
python render_profile_real.py outdir KIND [size samples]"""
import sys, itertools, numpy as np, bpy, cv2
COL = {"i": (40,225,210), "j": (255,120,40), "k": (150,105,255)}; CREAM = (255,214,140)
N = np.array([0,1,1,1])/3**.5
B = np.array([[0,2,-1,-1]/np.sqrt(6), [1,0,0,0], [0,0,-1,1]/np.sqrt(2)])
U = {n: np.eye(4)[m] for m, n in enumerate("1ijk")}
def lin(c, sat=1.6):
    c = np.array(c)/255; c = np.clip(c.mean() + (c-c.mean())*sat, 0, 1); return tuple(c**2.2) + (1,)

def view(p, a, t):
    x, y, z = np.atleast_2d(p).T; c, s = np.cos(a), np.sin(a); x, z = x*c+z*s, -x*s+z*c
    c, s = np.cos(t), np.sin(t); y, z = y*c-z*s, y*s+z*c
    return np.c_[x, y, z]

def geometry(kind):
    curves, balls = [], []
    if kind in "AB":
        a, t = {"A": (18, .30), "B": (339, .27)}[kind]; a = np.radians(a)
        st = lambda v: (np.atleast_2d(v) @ B.T)/(1 - np.atleast_2d(v) @ N)[:, None]
        th = np.linspace(0, 2*np.pi, 360, endpoint=False)
        for n, c in COL.items(): curves.append((view(st(np.outer(np.cos(th), U["1"]) + np.outer(np.sin(th), U[n])), a, t), c, True))
        for n in "1ijk":
            for s in (1, -1): balls.append((view(st(s*U[n]), a, t)[0], CREAM if n == "1" else COL[n], 1.35 if n == "1" else 1.0))
    else:
        def pl(a, b, t):
            R = np.eye(4); R[a,a] = R[b,b] = np.cos(t); R[a,b] = -np.sin(t); R[b,a] = np.sin(t); return R
        ph = 2*np.pi*.38
        V = np.vstack([np.eye(4), -np.eye(4)]) @ (pl(1,2,.42) @ pl(0,2,.33) @ pl(0,3,ph) @ pl(1,2,ph) @ pl(0,1,.5) @ pl(2,3,.35)).T
        P = V[:,:3]/(1.9 - V[:,3])[:,None]; QC = [CREAM, COL["i"], COL["j"], COL["k"]]*2
        for a, b in itertools.combinations(range(8), 2):
            if abs(a-b) != 4: curves.append((np.array([P[a], P[b]]), (255,200,110), False))
        balls = [(P[m], QC[m], 1.0) for m in range(8)]
    allp = np.vstack([c[0] for c in curves] + [b[0][None] for b in balls])
    mid = (allp.min(0) + allp.max(0))/2; s = 1/np.linalg.norm((allp-mid)[:, :2], axis=1).max()
    return [((p-mid)*s, c, cy) for p, c, cy in curves], [((p-mid)*s, c, r) for p, c, r in balls]

def principled(name, **kw):
    m = bpy.data.materials.new(name); m.use_nodes = True; b = m.node_tree.nodes["Principled BSDF"]
    for k, v in kw.items(): b.inputs[k].default_value = v
    return m

def tube(pts, r, m, cyclic):
    cu = bpy.data.curves.new("c", "CURVE"); cu.dimensions = "3D"; cu.bevel_depth = r; cu.bevel_resolution = 10; cu.use_fill_caps = True
    s = cu.splines.new("POLY"); s.points.add(len(pts)-1); s.use_cyclic_u = cyclic
    for p, q in zip(s.points, pts): p.co = (*q, 1)
    o = bpy.data.objects.new("t", cu); bpy.context.scene.collection.objects.link(o); o.data.materials.append(m)

def ball(p, r, m):
    bpy.ops.mesh.primitive_uv_sphere_add(radius=r, location=tuple(p), segments=64, ring_count=32)
    bpy.ops.object.shade_smooth(); bpy.context.object.data.materials.append(m)

def build(kind, size, samples):
    bpy.ops.wm.read_factory_settings(use_empty=True); sc = bpy.context.scene
    curves, balls = geometry(kind)
    R = .020 if kind == "C" else .034; RB = .062 if kind == "C" else .078
    glass = principled("glass", **{"Base Color": (1,1,1,1), "Roughness": 0.02, "Transmission Weight": 1.0, "IOR": 1.47})
    cores = {}
    def core(c, e):
        if (c, e) not in cores: cores[(c, e)] = principled("core", **{"Base Color": lin(c), "Emission Color": lin(c), "Emission Strength": e})
        return cores[(c, e)]
    for pts, c, cyc in curves:
        tube(pts, R, glass, cyc); tube(pts, R*.62, core(c, 3.2), cyc)
    for p, c, k in balls:
        ball(p, RB*k, glass); ball(p, RB*k*.55, core(c, 6.0))
    lowest = min(p[:,1].min() for p, _, _ in curves) - RB*1.4
    bpy.ops.mesh.primitive_plane_add(size=80, location=(0, lowest - .05, 0), rotation=(np.pi/2, 0, 0))
    bpy.context.object.data.materials.append(principled("floor", **{"Base Color": (.0025,.003,.005,1), "Roughness": .2, "Metallic": 0.0, "Coat Weight": 1.0, "Coat Roughness": .04}))
    tgt = bpy.data.objects.new("tgt", None); sc.collection.objects.link(tgt); tgt.location = (0, -.16, 0)
    cam = bpy.data.cameras.new("cam"); co = bpy.data.objects.new("cam", cam); sc.collection.objects.link(co); sc.camera = co
    co.location = (0, 1.5, 8); cam.sensor_width = 36; cam.lens = 36*8.14/(2*1.50)
    t = co.constraints.new("TRACK_TO"); t.target = tgt; t.track_axis = "TRACK_NEGATIVE_Z"; t.up_axis = "UP_Y"
    cam.dof.use_dof = True; cam.dof.focus_object = tgt; cam.dof.aperture_fstop = 1.4
    for loc, e, col, sz in (((3.5, 5, 5), 420, (1, .96, .9), 5), ((-6, 2, 3), 260, (.55, .7, 1), 6), ((0, 7, -2.5), 300, (.6, .7, 1), 3)):
        l = bpy.data.lights.new("l", "AREA"); l.energy = e; l.size = sz; l.color = col
        lo = bpy.data.objects.new("l", l); lo.location = loc; sc.collection.objects.link(lo)
        con = lo.constraints.new("TRACK_TO"); con.target = tgt; con.track_axis = "TRACK_NEGATIVE_Z"; con.up_axis = "UP_Y"
    w = bpy.data.worlds.new("w"); sc.world = w; w.use_nodes = True
    w.node_tree.nodes["Background"].inputs[0].default_value = (.0012, .003, .008, 1)
    sc.render.engine = "CYCLES"; sc.cycles.device = "CPU"; sc.cycles.samples = samples; sc.cycles.use_denoising = True
    sc.cycles.max_bounces = 16; sc.cycles.transmission_bounces = 16; sc.cycles.glossy_bounces = 8
    sc.render.resolution_x = sc.render.resolution_y = size; sc.render.resolution_percentage = 100
    sc.render.image_settings.file_format = "OPEN_EXR"; sc.render.image_settings.color_depth = "32"
    return sc

def post(src, out, final=800):
    """Bloom in linear light, filmic tone curve, light vignette and grain."""
    I = bpy.data.images.load(src); S = I.size[0]; buf = np.empty(S*S*4, np.float32); I.pixels.foreach_get(buf)
    im = np.ascontiguousarray(buf.reshape(S, S, 4)[:, ::-1, 2::-1])           # camera is rolled 180 degrees by its constraint; BGR, scene-linear
    hot = np.clip(im - 1.0, 0, 40); sm = cv2.resize(hot, (S//4, S//4), interpolation=cv2.INTER_AREA)
    bloom = sum(cv2.GaussianBlur(sm, (0,0), s*S/1600)*g for s, g in ((3,.08), (10,.045), (32,.022), (80,.010)))
    im = im + cv2.resize(bloom, (S, S))
    a, b, c, d, e = 2.51, .03, 2.43, .59, .14; x = im*.8                         # ACES-style curve
    im = np.clip((x*(a*x+b))/(x*(c*x+d)+e), 0, 1)**(1/2.2)
    yy, xx = np.mgrid[0:S, 0:S].astype(np.float32); r2 = ((xx-S/2)**2 + (yy-S/2)**2)/(S/2)**2
    im *= (1 - .22*np.clip(r2, 0, 2))[..., None]
    im += (np.random.default_rng(1).normal(0, .006, im.shape[:2])[..., None]).astype(np.float32)
    cv2.imwrite(out, cv2.resize((im*255).clip(0,255).astype(np.uint8), (final, final), interpolation=cv2.INTER_AREA))

if __name__ == "__main__":
    o, k = sys.argv[1], sys.argv[2]; size = int(sys.argv[3]) if len(sys.argv) > 3 and k != "post" else 1600; smp = int(sys.argv[4]) if len(sys.argv) > 4 else 256
    if k != "post":
        sc = build(k, size, smp); sc.render.filepath = f"{o}/raw_{k}.exr"; bpy.ops.render.render(write_still=True)
    for kk in (sys.argv[3:] if k == "post" else [k]): post(f"{o}/raw_{kk}.exr", f"{o}/real_{kk}.png")
