# How many Fermat quotient Wronskians can supply an abc bound?

**Unconditional obstruction, formalized.** A bounded number of contributing
primes fails, even with adaptive choice and arbitrary integral coefficients.
With all primes available, the desired short combination is equivalent to
the existing Tier0.AbcAt hypothesis, preserving its constant. The existence
of such a bound for all triples remains open in this work.

## Exact span

For positive coprime a,b and c=a+b put T=abc and R=rad(T). Use Buium's
Fermat quotient on the integers and the following determinant.

    δ_p(x) = (x − x^p)/p
    W_p(x,y) = x δ_p(y) − y δ_p(x)
    p W_p(x,y) = xy (x^(p−1) − y^(p−1))

Let P be any set of primes, even infinite. For each odd p in P take the
two rows W_p(a,b) and W_p(a,c). If 2 is available use c W₂(a,b) and
b W₂(a,c). The correction is necessary for the divisibility argument.
For example W₂(1,8) = −28 fails divisibility by 12 for (1,8,9).

Write I(P) for the ideal of finite integer combinations of those rows,
and D(P) for the product of the distinct primes in P dividing T. Then

    I(P) ⊆ (T/D(P)) ℤ, with equality whenever 2 ∈ P or 3 ∈ P.

* For each row w at p, T divides pw. For odd p this uses the even
  exponent p−1, and at 2 it uses the correction. Consequently T/D(P)
  divides w. This direction needs neither coprimality nor a base prime.
* At 3, if u and v are the two rows, u−v=Ta and −v−2u=Tb.
  At 2 the corresponding identities are 2u−2v=Ta and −2v=Tb.
  Bézout gives T in I(P) in either case.
* For every p in P dividing T, use the first pair when p divides ab,
  the second when p divides c. Exactly one input is divisible by p.
  Thus pw=Tk with p not dividing k. Writing d=T/D(P) gives
  w=d (D(P)/p) k. Its coefficient of d is a unit modulo p.
  Starting from D(P)d in the ideal, Bézout removes each prime in turn.
  This last operation is the generic lemma peel in the file
  Peel.lean (namespace Tier0.FermatRows).

A base prime cannot simply be omitted in general. With (1,4,5) and
P={5} the two rows have a common factor 3, absent from T/D(P)=4.

## The height test

Ask for a nonzero w in I(P) with |w| ≤ K ab R^ε. The necessary condition is

    c ≤ K D(P) R^ε.

When either base prime is available this condition is sufficient, since
one can take w=T/D(P). Thus all odd primes alone give the exact least
positive generator 2T/R, as 2 divides T. All primes with the corrected
2 rows give T/R. In the latter case the desired inequality becomes
c ≤ K R^(1+ε), pointwise and with the very same K. See fixed_constant
and abcAt_iff. No control over the size of Bézout coefficients is assumed.

## Adaptive obstruction

The theorem adaptive_obstruction in Adaptive.lean proves the following
quantifier order for every natural r and every real 0 ≤ ε < 1.

    ∃ n > 0, ∀ K > 0, ∃ k₀, ∀ k ≥ k₀, ∀ P with |P ∩ primes(T)| ≤ r,
      no nonzero w in I(P) satisfies |w| ≤ K ab R^ε
      for (a,b,c) = (1, 2^(kn)−1, 2^(kn)).

Even infinitely many noncontributing primes can be included.

Choose n with (r+1) φ(n) < (1−ε)n using Euler's product and divergence
of the sum of reciprocal primes. Put x=2^k. Each prime p dividing x^n−1
satisfies log p ≤ φ(n) log x + 2^n. Here is the elementary argument
formalized in Layers.lean and OrderBound.lean.

Give each power p^j dividing x^n−1, j≥1, weight log p. Assign it to
the order d of x modulo p^j, and let L(d) be the total in that class.
For each m dividing n the orders dividing m account for exactly
log(x^m−1). Subtract the identity summing φ(d) log x over d dividing m.
The error of this sum is at most log 2 ≤ 1. Induction over proper divisors
therefore yields |L(m)−φ(m) log x| ≤ 1+Σ_{i<m} 2^i = 2^m.
Now use that φ(d) divides φ(n) for d dividing n. This proof avoids
any distribution hypothesis on the factors of Mersenne numbers.

Since R ≤ 2c, the necessary condition would imply

    ((1−ε)n − r φ(n)) k log 2 ≤ log K + r(2^n + log 2) + ε log 2.

The left side grows with k. The right side is fixed. No analytic step in
this proof is left on paper. The obstruction concerns this specified span
and ceiling. It does not exclude an argument using unbounded support,
a different family of auxiliary quantities or a different height estimate.

For a small check take c=2^20, a=1, b=c−1, K=1, ε=1/2. The radical is
419430 and even the two largest available primes give D ≤ 41·31=1271.
Then D²R ≤ 677564418630 < 1099511627776 = c². The abc inequality itself
holds here, since R³ exceeds c².

## Sources and replay

* [Buium's survey](https://arxiv.org/abs/1308.5194) describes the Fermat
  quotient operator. [Pasten](https://arxiv.org/abs/2106.16165) studies
  another lattice, with a Leibniz rule and additivity on one chosen equation.
  Here the objects combined are the integer values of two determinants.
* This work makes no attribution about any unreleased argument. The
  [description of the statements](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/)
  records the rational target. No theorem from that archive is imported.
  No priority claim.
* Parent c86cba21715958ea16c6484a9da4d173e03c9f82. Dedicated clean
  replay with Lean 4.33.1 at 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
  and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The repository
  root uses 4.35.0-rc2. Temporary copies of the two pinned parent files
  use the older Real.Basic import path and an extra nonnegativity goal
  in an unrelated factorial proof. Definitions remain unchanged.
  The root files are untouched.

From the repository root, with elan and Python 3 installed, run

```bash
git clone https://github.com/leanprover-community/mathlib4.git mathlib-pinned
git -C mathlib-pinned checkout 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib-pinned && lake exe cache get)
ABC_MATHLIB="$PWD/mathlib-pinned" bash research/wronskian/replay.sh
```

The replay enforces fatal warnings, checks all 57 named axiom reports
(40 new) against the standard allowlist, and runs independent exact
integer regressions in normal and optimized Python. The dedicated
workflow uses the PR head SHA.
