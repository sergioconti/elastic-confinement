# Writes the triangulations in Figure 4.1 of formalization.pdf as the Lean file Confinement/Mesh/AcuteData.lean.
# They are the Delaunay triangulations of the points in its caption and on the boundary. All computations are with integers.
# Usage: python3 meshes.py > ../Confinement/Mesh/AcuteData.lean
import itertools,os
here=os.path.dirname(os.path.abspath(__file__))
N=16
# the interior vertices, from the caption of Figure 4.1
blocks=[[(6,6),(10,10),(5,11),(11,5)],
  [(7,2),(9,2),(3,7),(13,7),(3,9),(13,9),(8,8)],
  [(7,2),(9,2),(3,7),(14,7),(3,9),(14,9),(8,8),(13,3),(7,13),(9,13)]]
def bd(k):  # k smaller sides: bottom, right
    n=[4 if k>=1 else 2, 4 if k>=2 else 2,2,2]; P=[]
    for side,m in enumerate(n):
        for j in range(m):
            t=N*j//m; P.append([(t,0),(N,t),(N-t,N),(0,N-t)][side])
    return P
def orient(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def det(a,b,c,z):
    r=[(p[0]-z[0],p[1]-z[1],(p[0]-z[0])**2+(p[1]-z[1])**2) for p in (a,b,c)]
    (a1,a2,a3),(b1,b2,b3),(c1,c2,c3)=r
    return a1*(b2*c3-b3*c2)-a2*(b1*c3-b3*c1)+a3*(b1*c2-b2*c1)
meshes=[]
for k,I in enumerate(blocks):
    P=I+bd(k);tr=[]
    for t in itertools.combinations(range(len(P)),3):
        a,b,c=[P[i] for i in t]
        o=orient(a,b,c)
        if o==0: continue
        if o<0: b,c=c,b
        if all(det(a,b,c,z)<0 for z in P if z not in(a,b,c)): tr.append((a,b,c))
    m=min((t[(i+1)%3][0]-t[i][0])*(t[(i+2)%3][0]-t[i][0])+(t[(i+1)%3][1]-t[i][1])*(t[(i+2)%3][1]-t[i][1]) for t in tr for i in range(3))
    assert m>0 and sum(orient(*t) for t in tr)==2*N*N  # acute, and they cover the square
    meshes.append(tr)
print(open(os.path.join(here,'../Confinement/Mesh/Node.lean')).read().split('import')[0]+'''import Mathlib.Data.Int.Notation

/-!
# The acute triangulations: data

[CM], Figure 4.1. The file is written by `scripts/meshes.py`. The triangles are in the square
`[0, 16]²` and their vertices are in counterclockwise order.
-/

namespace Confinement

/-- A triangle with integer vertices. -/
abbrev ITri := (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)
''')
# the second triangulation, reflected so that the smaller neighbors are at the right side
meshes.append([[(16-y,16-x) for x,y in t] for t in meshes[1]])
names=['No smaller neighbors.','Smaller neighbors at the bottom side.','Smaller neighbors at the bottom and right sides.',
  'Smaller neighbors at the right side: `mesh1`, reflected.']
for k,tr in enumerate(meshes):
    ts=[]
    for t in tr:
        if orient(*t)<0: t=(t[0],t[2],t[1])
        ts.append('('+', '.join('(%d, %d)'%p for p in t)+')')
    print('/-- %s -/\ndef mesh%d : List ITri :=\n  ['%(names[k],k)+',\n   '.join(ts)+']\n')
print('end Confinement')
