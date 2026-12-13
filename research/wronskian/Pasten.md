# A sharp growth obstruction for Pasten's derivative

All the results below are unconditional Lean theorems. The definitions
follow [Pasten](https://arxiv.org/abs/2106.16165) and
[Laniewski and Müller, §4](https://arxiv.org/abs/2610.26490).
The latter give the image of the whole group of derivations on a fixed
triple. Here we keep track of an individual derivative. We impose no
global boundedness assumption because every evaluation is a finite sum.
Only the prime coordinates of the integer function ψ are read.

## Exact denominators

For positive x write

    d(x) = Σ_{p|x} (x/p) v_p(x) ψ(p)
    A(x) = {p | x : p does not divide v_p(x) ψ(p)}
    D(x) = product of the primes in A(x).

The set A(x) can be strictly smaller than the support of ψ on x.
For example ψ(2)=1 gives d(4)=4 and D(4)=1.

For every integer t, the lemma den_iff in Denominator.lean gives

    x | t d(x)   iff   D(x) | t.

To isolate a prime p, multiply by the other distinct prime factors.
All other terms vanish modulo x. Cancelling x/p leaves a congruence
modulo p, where the multiplier is a unit. Conversely a multiple of
D(x) clears every term separately.

For positive coprime a,b with a+b=c and d(a)+d(b)=d(c), let
W=a d(b)−b d(a) and T=abc. WronskianDen.lean proves wr_gcd,

    D(a) D(b) D(c) gcd(T, |W|) = T.

Indeed, modulo b the surviving term is a d(b) with a invertible.
Swap the two arguments for a and use W=a d(c)−c d(a) for c.
Combine the three coprime moduli, then use the reduced denominator
criterion for W/T. This also covers W=0.

When a=1 and c=q^m for prime q, additivity gives W=d(b)=d(c).
As c/q is coprime to b, coordinate_gcd in PrimeCoordinate.lean gives

    D(b) gcd(b, m |ψ(q)|) = b.

The integer D(b) is squarefree. Its factors are precisely the primes
p dividing b for which p^v_p(b) fails to divide m ψ(q).

## Sharp exponent on a family of primitive triples

Fix any natural r and real η>0. There exists a positive integer n such
that for every K>0 and every sufficiently large k, with m=2kn, c=2^m
and b=c−1, the following hold together.

* Every ψ additive at (1,b,c) with W nonzero and |A(b)| ≤ r has
  |ψ(2)| > K c^(1−η). There is no restriction on the number of inactive
  prime coordinates, even on b. Since 2 divides c, the bound also holds
  for the maximum absolute prime coordinate on the triple.
* There is such a ψ with A(b) empty, supported only at 2 and 3, and
  every coordinate has absolute value less than c^(1+η).

This is sharp_growth in SharpGrowth.lean. The family may depend on η
and r. The lower estimate in coordinate_growth holds even for m=kn.

For the proof, coordinate_lower forces b ≤ D(b) m |ψ(2)|. Apply the
order bound from OrderBound.lean to each active prime of b to get

    log D(b) ≤ r (φ(n) k log 2 + 2^n + log 2)

for m=kn. Choose (r+1)φ(n)<ηn by thin. If |ψ(2)| ≤ K c^(1−η),
then (ηn−rφ(n)) k log 2 ≤ log k plus a constant independent of k.
The lemma absorb proves the contradiction using log u ≤ u−1.

Pass to even exponents for the upper witness. Then 3 divides b.
With e=v₃(b), set ψ(2)=be and ψ(3)=3m(c/2), zero elsewhere.
Both evaluations equal bem(c/2), which is positive. The factor 3 in
ψ(3) makes it inactive on b. Since 3^e ≤ b < 2^m, e < m. Every
coordinate is at most 3mc, eventually below c^(1+η). See TwoSites.lean
and upper_absorb. In particular, the lower bound is nonvacuous.

## Scope and verification

This extends the determinant obstruction at commit
8a629018da48453e493a077fb2f7c3e068a7959c to the indicated operator.
The proof reuses the support cost bound, without identifying the two
derivatives. It excludes a uniform power saving for bounded active
support. The [unrestricted criterion](Mersenne.md) identifies the remaining
radical bound on this family. The general abc question remains unresolved.
No claim of historical priority.

Use the [pinned replay](README.md#sources-and-replay). The additional
Python checks use exact fractions to recover denominator products on
87,555 assignments, including negative coefficients and degeneracies.
They test 256 even exponents and include negative controls for lost
coprimality, lost additivity and a perturbed upper witness.

## A lower bound with unrestricted support

Let r be an odd prime, m=r^k with k positive, b=2^m−1 and c=2^m.
Suppose d(b)=d(c)≠0. Write S for the prime factors of b with nonzero
coordinate and H for the maximum absolute coordinate on S. Then

    m r < Σ_{p∈S} |ψ(p)| 2r/p ≤ H(1+log |S|) ≤ H(1+log m).

This is unrestricted_height in HeightFloor.lean. In particular the
numerator is m² for a prime exponent. Taking k=2 ensures b is composite
because 2^r−1 is a proper divisor. Neither result assumes squarefreeness.

Indeed ord_p(2) is a nontrivial divisor of r^k, so 2r divides p−1
and p does not divide m. Write u=|ψ(2)|. The denominator identity forces
v_p(b) ≤ 1+v_p(u) ≤ u. The triangle inequality on d(b)=cmψ(2)/2
now gives the first strict inequality after cancelling u>0 and using
b<c. In increasing order the j-th prime in S is at least 1+2rj.
Summing 1/j gives the logarithm, and 2^|S| ≤ b < 2^m. The spacing and
logarithm estimates are both proved in PrimeSpacing.lean.

The dependence on the actual number of coordinates is useful here.
Coordinates which vanish only modulo their own prime are still counted.
This logarithmic-height obstruction leaves room for a power saving in c.
