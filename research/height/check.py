"""Independent direct evaluation, no symbolic simplifier or external libraries."""
from itertools import product
from math import gcd


def check(ok, *extra):
    if not ok:
        raise AssertionError(extra)


def delta(p, x):
    q, r = divmod(x - x**p, p)
    check(r == 0, p, x)
    return q


def row(p, x, y, z):
    return (z if p == 2 else 1) * (x*delta(p, y) - y*delta(p, x))


def rows(b, p):
    return row(p, 1, b, b+1), row(p, 1, b+1, b)


def exact():
    for t in range(1, 2001):
        b = 15*t
        u, v = rows(b, 3)
        x, y = rows(b, 5)
        w = (19*t+2)*u - 28*t*v + (1+6*t)*x + (1-6*t)*y
        check(15*w == b*(b+1), t)
        check(gcd(u,v,x,y) == w, t)
        check(b < 80*max(19*t+2,28*t,1+6*t,6*t-1), t)
    # Equality at the small-prime cutoff, so strictness matters.
    b = 5
    u, v = rows(b, 2)
    x, y = rows(b, 3)
    check(gcd(u,v,x,y)*6 == b*(b+1))
    # Without the coefficient condition the top term may almost cancel.
    t = 1
    check(sum(a*z for a,z in zip((21,-28,7,-5), rows(15,3)+rows(15,5))) == 16)
    print('exact certificates and gcd checks', 2000)


def brute():
    count = short = 0
    for b in [*range(1,46), 159,160,161,319,320,321]:
        t = b*(b+1)
        a,c = rows(b,2)
        d,e = rows(b,3)
        f,g = rows(b,5)
        for i,j,k,l,r,s in product(range(-2,3), repeat=6):
            count += 1
            w = i*a+j*c+k*d+l*e+r*f+s*g
            if 0 < 6*abs(w) < t:
                short += 1
                check((r or s) and b < 80*max(map(abs,(i,j,k,l,r,s))), b,w)
    check(short > 0)
    print('finite signed combinations',count,'short',short)


def dominant():
    count = 0
    ps = (2,3,5,7,11,13,17,19,23,29,31,37,41,43)
    for p in ps[2:]:
        for h in (1,2,5,9):
            for b in (16*p*h,16*p*h+1,100*p*h):
                low = h*sum(abs(x)+abs(y) for x,y in (rows(b,q) for q in ps if q<p))
                x,y = rows(b,p)
                check(4*low <= b**(p-1))
                for u,v in product(range(-h,h+1), repeat=2):
                    if not (u or v):
                        continue
                    count += 1
                    top = abs(u*x+v*y)
                    check(2*top >= b**(p-1))
                    check(4*(top-low) >= b**(p-1))
    print('largest-pair tests against total lower envelope',count)


if __name__ == '__main__':
    exact()
    brute()
    dominant()
