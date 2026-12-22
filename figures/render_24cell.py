"""24-cell (the 24 unit Hurwitz quaternions = binary tetrahedral group) as glass neon, Blender Cycles.
python render_24cell.py outdir [size samples]   (needs bpy, numpy, opencv; uses render_profile_real.py next to it)"""
import sys, os, itertools, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import render_profile_real as R, bpy
Q8 = np.vstack([np.eye(4), -np.eye(4)])
HALF = np.array(list(itertools.product((.5, -.5), repeat=4)))
V = np.vstack([Q8, HALF]); assert len(V) == 24 and np.allclose((V**2).sum(1), 1)
E = [(a, b) for a, b in itertools.combinations(range(24), 2) if abs(np.linalg.norm(V[a]-V[b]) - 1) < 1e-9]
assert len(E) == 96 and all(sum(a in e for e in E) == 8 for a in range(24))
QC = [R.CREAM, R.COL["i"], R.COL["j"], R.COL["k"]]*2; PINK = (255, 90, 150); GOLD = (255, 200, 110); BLUE = (90, 150, 255)
def geometry(_):
    def pl(a, b, t):
        M = np.eye(4); M[a,a] = M[b,b] = np.cos(t); M[a,b] = -np.sin(t); M[b,a] = np.sin(t); return M
    W = V @ (pl(0,3,.55) @ pl(1,2,.35) @ pl(0,1,.3) @ pl(2,3,.2) @ pl(1,3,.45)).T
    P = W[:,:3]/(2.2 - W[:,3])[:,None]
    P = R.view(P, .5, .28)
    curves = [(np.array([P[a], P[b]]), BLUE if a >= 8 else GOLD, False) for a, b in E]   # a<b, so a>=8 means both half-type
    balls = [(P[m], QC[m] if m < 8 else PINK, 1.25 if m < 8 else .6) for m in range(24)]
    allp = P; mid = (allp.min(0)+allp.max(0))/2; s = 1/np.linalg.norm((allp-mid)[:, :2], axis=1).max()
    return [((p-mid)*s, c, cy) for p, c, cy in curves], [((p-mid)*s, c, r) for p, c, r in balls]
R.geometry = geometry
_tube, _pr = R.tube, R.principled
R.tube = lambda pts, r, m, cyclic: _tube(pts, r*.55, m, cyclic)                  # 96 edges: thinner tubes
def principled(name, **kw):
    if "Emission Strength" in kw: kw["Emission Strength"] *= .55
    return _pr(name, **kw)
R.principled = principled
if __name__ == "__main__":
    o = sys.argv[1]; size = int(sys.argv[2]) if len(sys.argv) > 2 else 1600; smp = int(sys.argv[3]) if len(sys.argv) > 3 else 128
    sc = R.build("C", size, smp); sc.render.filepath = f"{o}/raw_24.exr"; bpy.ops.render.render(write_still=True)
    R.post(f"{o}/raw_24.exr", f"{o}/real_24.png", 1200)
