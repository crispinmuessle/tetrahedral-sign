"""Python 3. Recheck each saved root and norm witness, including the real twist."""
import csv
from collections import Counter
from pathlib import Path

def norm(v, f):
    # Determinant of multiplication in the power basis, by fraction-free elimination.
    a = [v]
    for _ in range(3):
        r = a[-1]
        a.append([x - r[-1]*y for x,y in zip([0]+r[:3], f)])
    prev, s = 1, 1
    for j in range(3):
        if not a[j][j]:
            k = next(k for k in range(j+1,4) if a[k][j])
            a[j],a[k] = a[k],a[j]
            s = -s
        q = a[j][j]
        for k in range(j+1,4):
            for i in range(j+1,4):
                a[k][i] = (q*a[k][i] - a[k][j]*a[j][i])//prev
        prev = q
    return s*a[3][3]

def leg(x,p):
    return {1:1, p-1:-1}[pow(x,(p-1)//2,p)]

def audit(stem,f):
    last = 0
    counts = Counter()
    with Path(__file__).with_name(stem+'.csv').open() as fd:
        rows = csv.reader(fd)
        next(rows)
        for row in rows:
            p,s,r,a,b,c,d = map(int,row)
            assert last < p < 10**8
            last = p
            assert (r**4+sum(x*r**j for j,x in enumerate(f)))%p == 0
            assert (a+r*(b+r*(c+r*d)))%p == 0
            n = norm([a,b,c,d],f)
            assert abs(n)==p
            if stem=='cubic163':
                assert s==leg(r*r-8,p)==leg(-r-2,p)==n//p
                counts[s]+=1
            else:
                u = leg((a-c)**2+(b-d)**2,3)
                assert leg(r*r-8,p)==u*(n//p)
                assert s==leg(r**3+3*r*r+r,p)==u
                counts[s,n//p]+=1
    print(stem, sum(counts.values()), counts)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Use standard Python without -O.")
    audit('cubic163',[9,2,-7,-1])
    audit('cubic61',[1,-3,-7,0])
