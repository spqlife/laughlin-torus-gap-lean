"""Independent theta-orbital tests. Truncated double precision, diagnostic only."""
from cmath import exp
from math import pi, sqrt, factorial
from itertools import product

def orbitals(z, m, cutoff=4):
    p = sqrt(pi*m)
    a = sqrt(pi/(p*sqrt(pi/2)))
    x, y = z.real, z.imag
    def term(t):
        return a * exp(-(y+pi*t/p)**2 + 1j*x*(y+2*pi*t/p))
    return [sum(term(i+m*k) for k in range(-cutoff,cutoff+1)) for i in range(m)]

def dot(u,v):
    return sum(a*b.conjugate() for a,b in zip(u,v))

def images(z,w,m,odd=True):
    p = sqrt(pi*m)
    for k,l in product(range(-3,4),repeat=2):
        a = p*complex(k,l)
        e = (z*(w+a).conjugate()+w*a.conjugate()).imag
        yield (-1)**(k*l*m*odd)*exp(-abs(w+a-z)**2/2+1j*e)

def modes(z,m,n,sign):
    table=[]
    for j in range(n):
        u=exp(2j*pi*j/n)
        c=exp(.5-sign*1j*(u*z.conjugate()).imag)
        table.append([c*b for b in orbitals(z+u,m)])
    jets=[[sqrt(factorial(k))*sum(exp(-2j*pi*j*k/n)*a for j,a in enumerate(col))/n
           for col in zip(*table)] for k in range(7)]
    return max(abs(dot(x,y)-(i==j)) for i,x in enumerate(jets) for j,y in enumerate(jets))

def test(m):
    p=sqrt(pi*m)
    z=p*(.49+.47j)
    w=p*(-.48-.49j)
    pts=[z,w,0j,(-.5+.5j)*p,(.5-.5j)*p,p*(1.29-1.7j)]
    err=max(abs(dot(orbitals(a,m),orbitals(b,m))-sum(images(a,b,m))) for a,b in product(pts,repeat=2))
    missing=abs(dot(orbitals(z,m),orbitals(w,m))-sum(images(z,w,m,False)))
    assert err<3e-12 and (missing>1 if m%2 else missing<3e-12)
    g=max(modes(a,m,64,1) for a in pts[:4])
    bad=modes(z,m,64,-1)
    alias=modes(z,m,8,1)
    assert g<1e-9 and min(bad,alias)>1e-6
    # Product of two actual section components, independently of the image formula.
    v=orbitals(z,m)
    i,j=sorted(range(m),key=lambda i: -abs(v[i]))[:2]
    target=v[i]*v[j]
    n=59
    def term(a,b):
        u=p*complex((a+.5)/n-.5,(b+.5)/n-.5)
        t=orbitals(u,m)
        return sum(q*q for q in images(z,u,m))*t[i]*t[j]
    total=m*sum(term(a,b) for a,b in product(range(n),repeat=2))/n**2
    assert abs(2*total-target)<1e-11 and abs(total-target)>.01
    print(f'M={m}, image err={err:.3g}, omit cocycle={missing:.3g}, max jet err={g:.3g}, '
          f'wrong gauge={bad:.3g}, 8-grid alias={alias:.3g}, pair err={abs(2*total-target):.3g}, '
          f'omit factor 2={abs(total-target):.3g}')
for flux in (32,33):
    test(flux)
