import Range
set_option autoImplicit false
set_option warningAsError true
namespace Tier0.FermatRows.Height

/-- With common denominator d, (q,r) approximates n/d via r/q.
    The strict inequality forces an integral linear relation. -/
theorem integer_relation {d n u v q r : ℤ} (hd : 0 < d)
    (h : |q| * |d*u+n*v| + |v| * |d*r-n*q| < d) :
    q*u + r*v = 0 := by
  have he : d*(q*u+r*v) = q*(d*u+n*v) + v*(d*r-n*q) := by ring
  have hlt : |d*(q*u+r*v)| < d := by
    rw [he]
    apply lt_of_le_of_lt (abs_add_le _ _) _
    rwa [abs_mul,abs_mul]
  rw [abs_mul,abs_of_pos hd] at hlt
  by_contra hn
  have h1 : 1 ≤ |q*u+r*v| := by
    have := abs_pos.mpr hn
    omega
  have := mul_le_mul_of_nonneg_left h1 hd.le
  linarith only [this,hlt]

/-- Two independent approximants cannot both beat the determinant bound. -/
theorem two_approximants {d n u v q r s t : ℤ} (hd : 0 < d)
    (huv : u ≠ 0 ∨ v ≠ 0) (hind : q*t-r*s ≠ 0) :
    d ≤ |q| * |d*u+n*v| + |v| * |d*r-n*q| ∨
    d ≤ |s| * |d*u+n*v| + |v| * |d*t-n*s| := by
  by_contra! h
  have h1 := integer_relation hd h.1
  have h2 := integer_relation hd h.2
  rcases huv with hu|hv
  · apply mul_ne_zero hind hu
    linear_combination t*h1 - r*h2
  · apply mul_ne_zero hind hv
    linear_combination q*h2 - s*h1

/-- Specialization to the two actual rows. The row correction at 2 is
    excluded. The determinant test itself makes no smoothness assumption. -/
theorem pair_separation {b u v q r s t : ℤ} {p : ℕ} (hb : 0 < b)
    (hp : p.Prime) (hp2 : p ≠ 2) (huv : u ≠ 0 ∨ v ≠ 0) (hind : q*t-r*s ≠ 0) :
    let E := - (p:ℤ)*pair b p u v + b*u + (b+1)*v
    b^p ≤ |q| * |E| + |v| * |b^p*r-(b+1)^p*q| ∨
    b^p ≤ |s| * |E| + |v| * |b^p*t-(b+1)^p*s| := by
  have h (z : ℤ) : (p:ℤ)*wr p 1 z = z-z^p := by
    have hh := clear_F hp z
    unfold F at hh
    linarith
  have he : - (p:ℤ)*pair b p u v + b*u + (b+1)*v = b^p*u+(b+1)^p*v := by
    simp only [pair,row,if_neg hp2]
    linear_combination -u*h b - v*h (b+1)
  dsimp only
  rw [he]
  exact two_approximants (by positivity) huv hind

#print axioms integer_relation
#print axioms two_approximants
#print axioms pair_separation
end Tier0.FermatRows.Height
