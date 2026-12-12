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
