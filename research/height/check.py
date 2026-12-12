"""Independent direct evaluation, no symbolic simplifier or external libraries."""
from itertools import product
from math import gcd, isqrt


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


def three_prime_test():
    # Independent attainable heights and a full meet-in-the-middle search below them.
    for t in range(1, 10001):
        b = 15*t
        h = (29*t+8)//7
        d = 7*h-29*t
        J = d % 2
        K = 1-J
        X = (d-3*J-2*K)//2
        k = K-h
        a = J-h, k, X-h, (-7*t-1-k)//2, -1-3*t, 3*t
        w = sum((rows(b, p) for p in (2, 3, 5)), ())
        check(max(map(abs, a)) == h, t, h, a)
        check(15*sum(i*z for i, z in zip(a, w)) == 2*b*(b+1), t)
        if t <= 6:
            r = range(1-h, h)
            targets = [i*b*(b+1)//30 for i in range(-4, 5) if i]
            lo = {i*w[0]+j*w[1]+k*w[2] for i,j,k in product(r, repeat=3)}
            for i,j,k in product(r, repeat=3):
                rhs = i*w[3]+j*w[4]+k*w[5]
                for target in targets:
                    check(target-rhs not in lo, t, h, target)
    print('exact three-prime identities 10000, exhaustive minimality t=1..6')


def pade_checks():
    # Use raw integer powers for the residual. The determinant product
    # checks the sign and normalization independently of the shift identity.
    count = 0
    for b in (1, 2, 15, 16, 187, 10**8+7):
        for p in range(1, 65):
            x = 2*b+1
            qs, rs = [1, x-p], [1, x+p]
            det = 2*p
            for a in range(p+1):
                if a >= 2:
                    for seq in (qs, rs):
                        seq.append((2*a-1)*x*seq[-1] + (p*p-(a-1)**2)*seq[-2])
                if a > 0:
                    if a > 1:
                        det *= (a-1)**2-p*p
                    check(qs[a-1]*rs[a]-rs[a-1]*qs[a] == det != 0, b, p, a)
                err = b**p*rs[a] - (b+1)**p*qs[a]
                check(abs(err)*(b+1)**(a+1) <= (p+a+1)**(2*a+1)*(b+1)**p, b, p, a)
                check(abs(qs[a]) <= (8*p*b)**a, b, p, a)
                count += 1
            check(err == 0, 'terminal exactness', b, p)
    # Even a very large gap cannot replace the height condition.
    for p in (5, 7, 11):
        b = (8*p)**6+1
        u, v = rows(b, p)
        check(min(abs(i*u+j*v) for i,j in product(range(-1,2),repeat=2)
                  if i or j) > b*(b+1), 'gap at m=0', p)
        g = gcd(u, v)
        a, z = v//g, -u//g
        check(a*u+z*v == 0 and max(abs(a), abs(z)) > 1, 'large coefficients', p)
    print('Padé residuals and consecutive determinants', count)


def endpoint_checks():
    # Exhaust small factors of genuine endpoints, including the cutoff case.
    count = 0
    for n in (1, 2, 3):
        for k in range(4):
            c = 2**(n*2**(k+1))
            remaining = c-1
            primes = [2]
            d = 3
            while d <= isqrt(remaining):
                if remaining % d == 0:
                    primes.append(d)
                    while remaining % d == 0:
                        remaining //= d
                d += 2
            if remaining > 1:
                primes.append(remaining)
            check(max(primes) > 2**(k+1), 'big factor', n, k)
            for r in range(5):
                cutoff = 2**(n*2**r)
                check(all((p-1) % 2**r == 0 for p in primes if p > cutoff),
                      'spacing', n, k, r)
                count += 1
    # An actual isolated index. Lower contributions are maximized in
    # absolute value using the triangle inequality over both orientations.
    c = 2**128
    b = c-1
    p = 257
    check((8*p)**8 < b and all(b*c % i == 0 for i in (2,3,5,17,p)),
          'finite gap assumptions')
    U, V = rows(b, p)
    low = b*sum(abs(z) for i in (2,3,5,17) for z in rows(b, i))
    # The leading powers cancel for (1,-1).
    check(abs(U-V)-low > b*c, 'gap under adverse lower signs')
    print('dyadic spacing tests', count, 'isolated index', p)


def spectrum_checks():
    # Compute the minimum max-norm for each small output, directly from
    # the six original integers. The two half-boxes are independent.
    count = 0
    for t in range(1, 7):
        b = 15*t
        w = sum((rows(b, p) for p in (2, 3, 5)), ())
        limit = 5*t
        r = range(-limit, limit+1)
        unit = b*(b+1)//30
        left = {}
        for i,j,k in product(r, repeat=3):
            z = i*w[0]+j*w[1]+k*w[2]
            cost = max(abs(i), abs(j), abs(k))
            left[z] = min(left.get(z, limit+1), cost)
        found = {}
        for i,j,k in product(r, repeat=3):
            z = i*w[3]+j*w[4]+k*w[5]
            cost = max(abs(i), abs(j), abs(k))
            for m in (1, 2, 3, 4):
                a = left.get(m*unit-z)
                if a is not None:
                    found[m] = min(found.get(m, limit+1), max(a, cost))
        expected = {4: (29*t+8)//7}
        for H in range(limit+1):
            if 7*H >= 34*t+1+5*((H+1)%2):
                expected[1] = H
                break
        check(found == expected, 'small spectrum', t, found, expected)
        count += (2*limit+1)**6
    print('exact spectrum by split enumeration t=1..6, box points', count)


def parity_search():
    # Every candidate c up to the witness has all prime factors below 68.
    # Enumerate the possible c by sorted factor lists, then factor c-1.
    bound = 154982971
    check((8*68)**3 > bound)
    primes = [p for p in range(2, 68) if all(p % i for i in range(2, isqrt(p)+1))]

    def smooth(n, b):
        for p in primes:
            if p >= 7 and (8*p)**3 >= b:
                break
            while n % p == 0:
                n //= p
        return n == 1

    def candidates(c, start):
        if c > 1 and c % 15 == 1 and smooth(c, c-1) and smooth(c-1, c-1):
            yield c
        for i in range(start, len(primes)):
            p = primes[i]
            if c*p > bound:
                break
            if p not in (3, 5):
                yield from candidates(c*p, i)

    misses = []
    for c in candidates(1, 0):
        t = (c-1)//15
        H = (34*t+7)//7
        if 7*H < 34*t+1+5*((H+1)%2):
            misses.append((c, H))
    check(misses == [(bound, 50184962)], 'first parity failure', misses)
    t = (bound-1)//15
    H = 50184963
    k = -H+(H+1)%2
    x, y = (-34*t-1-5*k)//2, (-2*t-1-k)//2
    coef = -k, -k, -x, -y, 1+3*t, -3*t
    w = sum((rows(bound-1, p) for p in (2, 3, 5)), ())
    check(max(map(abs, coef)) == H and
          30*sum(a*z for a, z in zip(coef, w)) == bound*(bound-1), 'parity witness')
    print('first missed parity surcharge', misses[0], 'next coefficients', coef)


if __name__ == '__main__':
    exact()
    brute()
    dominant()
    three_prime_test()
    pade_checks()
    endpoint_checks()
    spectrum_checks()
    parity_search()
