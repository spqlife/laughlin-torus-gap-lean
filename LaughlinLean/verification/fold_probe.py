"""Independent numerical falsification attempts for v5. No Lean or certificate imports.
Midpoint quadrature and finite image cutoffs are diagnostics only.
"""
from math import pi, sqrt, exp, factorial, fsum
from cmath import exp as cexp
from itertools import product


def images(z, w, M, p, flip=False, cut=2):
    # Holomorphic gauge. Odd flux requires the cocycle sign.
    for m, n in product(range(-cut, cut+1), repeat=2):
        a = p*complex(m, n)
        phase = (z*(w+a).conjugate()).imag
        phase += (-1 if flip else 1)*(w*a.conjugate()).imag
        yield (-1)**(M*m*n) * cexp(complex(-abs(z-w-a)**2/2, phase))


def kernel(z, w, M, p, **kw):
    terms = list(images(z,w,M,p,**kw))
    return sum(terms), 2*sum(t*t for t in terms)


def check(M, grid):
    p = sqrt(pi*M)
    z, a = (.475+.46j)*p, (-.49+.47j)*p
    target = kernel(z,a,M,p)[0]**2
    good, wrong, rw = 0j, 0j, []
    for i,j in product(range(grid),repeat=2):
        w = p * complex((i+.5)/grid-.5, (j+.5)/grid-.5)
        k,d = kernel(z,w,M,p)
        b = kernel(w,a,M,p)[0]
        good += d*b*b
        wrong += kernel(z,w,M,p,flip=True)[1]*b*b
        rw.append(abs(2*k*k-d))
    scale = M / grid**2
    err = abs(good*scale-target)
    neg = abs(wrong*scale-target)
    row = fsum(rw)*scale
    k,d = kernel(z,a,M,p)
    assert abs(k-kernel(a,z,M,p)[0].conjugate()) < 2e-13
    assert abs(k-kernel(z,a,M,p,cut=3)[0]) < 2e-13
    assert err < 1e-11 and row < 1e-9
    # At grid=M=32 a sign flip aliases exactly in the squared phase.
    if grid == M == 32:
        assert neg < 1e-11
        print('Aliasing detected at grid=M=32. This grid cannot reject the wrong phase.')
    else:
        assert neg > .001
    print(f'M={M} grid={grid}^2 reproduction error={err:.4g} wrong phase={neg:.4g} row={row:.6g}')


def geometry(M):
    p = sqrt(pi*M)
    # Explicit seam and origin samples alongside the regular grid.
    pts = [p*(k/100-.5) for k in range(101)] + [0.,p/2,-p/2]
    theta = max(fsum(exp(-(x+n*p)**2/4) for n in range(-6,7)) for x in pts)
    gamma = 1.25*theta**2
    windows = max(sum(abs(x+n*p)<=6 for n in range(-6,7)) for x in pts)
    copies = max(sum((x+i*p)**2 + (y+j*p)**2 < 36 for i,j in product(range(-2,3),repeat=2))
                 for x,y in product(pts, repeat=2))
    print(f'M={M} max sampled Gaussian={gamma:.10f} disk={copies} square={windows**2}')
    if M>=32:
        assert gamma <= 1.2699 and copies <= windows**2 <= 4
    else:
        assert gamma > 1.2699 and copies > 4


if __name__ == '__main__':
    for M in (32,33,40,4):
        geometry(M)
    for M in (32,33):
        for grid in (32,47,64):
            check(M,grid)
    tail = exp(-25)*fsum(25**j/factorial(j) for j in range(16))
    assert tail < .023
    print(f'Poisson tail at 25 through degree 15 = {tail:.12f}')
    print('PASS (sampling only)')
