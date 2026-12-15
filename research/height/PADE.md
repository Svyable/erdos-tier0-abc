# Integer Padé estimates for the Fermat quotient rows

The input is the coefficient presentation at (1,b,b+1) in the height
README. At odd p the two rows are (b−b^p)/p and (b+1−(b+1)^p)/p.
Keep the corrected pair at 2. Zero pairs are dropped from the active set.

## A finite separation theorem

In the namespace Tier0.FermatRows.Height.Pade, the theorem **gap** allows
an arbitrary finite active set of primes, even outside the triple.
Let p be its largest member and m any nonnegative integer. Assume

    p ≥ 2m+5
    p−i ≥ 2m+2 for every other member i
    (8p)^(2m+6) < b
    H ≤ b^m.

Then |W| > b(b+1). In particular exact cancellation is also excluded.
At m=0 the bound applies to coefficients in {−1,0,1}. Dropping the
budget permits exact cancellation using a single pair and the reversed,
negated coefficients divided by the gcd.

## How the proof works

For x=2b+1, define D₀=1, D₁=x−ep and

    D_{a+1} = (2a+1)x D_a + (p²−a²) D_{a−1}   (a ≥ 1).

The signs e=1 and e=−1 give q_a and r_a respectively. The consecutive
determinant starts at 2p and picks up the factor a²−p² at step a.
Thus adjacent approximants are independent exactly where the argument
uses them, at degrees m and m+1 with m<p.

The parameter shift in Pade.lean yields an error recurrence. Write
E_a(p)=b^p r_a−(b+1)^p q_a. Then

    2 E_{a+1}(p+1) = x E_{a+1}(p) − (p+a+1) E_a(p).

PadeBounds.lean proves by induction, for every b≥1 and every p,a≥0,

    |E_a(p)| (b+1)^(a+1) ≤ (p+a+1)^(2a+1) (b+1)^p.

It also gives |q_a| ≤ (8pb)^a for 1≤p and a≤p. These bounds involve
only integers. PadeGap.lean applies the determinant inequality from
Separation.lean to the actual pair and sums all possible lower contributions.
The full cost includes both orientations, the two corrected rows and all
sign patterns. No Padé existence hypothesis is used.

## From a finite gap to one increasing sequence

The endpoint argument uses powers of two throughout. Given a natural
exponent A, set m=A+1 and L=2m+6. Choose a positive n with L φ(n)<n.
For all sufficiently large k put

    c = (2^n)^(2^(k+1)),    b = c−1,    T = bc,    R = rad(T).

* **smooth_budget** (file SmoothBudget.lean) applies the
  existing order estimate to the rearrangement c=(2^(2^(k+1)))^n.
  All odd prime divisors p of T satisfy (8p)^L < b uniformly in p.
* **Dyadic.lean** uses the order of 2^n modulo each odd p dividing b.
  That order is a power of two. Above (2^n)^(2^r) the primes are all
  1 modulo 2^r. Taking r=2m+2 gives the gap for any largest index
  beyond B=(2^n)^(2^r)+2m+5. The prime divisors of
  (2^n)^(2^k)+1 have order 2^(k+1), so R>2^(k+1).
* **Realize.lean** turns membership in the ideal of the actual prime
  divisors into finite coefficient vectors by induction on the span.
  It then removes zero pairs. The result Rep c H w has precisely the
  original support restrictions, with repeated coefficients consolidated.
* **Superpoly.lean** proves polynomial_barrier. For each A there are
  fixed n>0 and F>0 such that eventually along these endpoints, every
  nonzero value W of height at most c^A satisfies T ≤ F |W|. Indeed,
  c^A ≤ b^m eventually. If |W| ≤ T the largest active prime must be
  at most B. Multiplying all rows by F=B! clears every denominator.
  The case |W|>T needs no estimate. The constant F depends on A and n.
* **TwoScales.lean** combines the diagonal choice with the earlier
  three-and-five witness. The theorem two_scales gives one strictly
  increasing C such that at c=C(j) a nonzero value below T/6 in
  absolute value exists with height at most 2c. The least positive value
  w=T/R is attained, and every representation of w costs height >c^j.

The quantified definitions are Rep, Barrier, Hard and Hit. Hard includes
attainment, minimality among all nonzero absolute values, and the lower
bound on every representation of the same w. The diagonal uses classical
choice from cofinal endpoints. The proof does not claim that the diagonal
is the specific primorial sequence in the manuscript.
The [full-support extension](SPECTRUM.md) now gives both exact thresholds
and the short spectrum on a common increasing sequence. It gives no
conclusion on the truth of abc or on other arithmetic derivatives.

## Reproduction

Use the height replay in this directory with the pinned Mathlib checkout
described in README.md. The full run checks 122 named declarations, including
27 added for the full-support spectrum. The two additional
pinned source files Peel.lean and ExactSpan.lean belong to the existing
ideal calculation. All theorem files include explicit axiom reports,
with the pow_gt report added in the temporary copy by the replay.
