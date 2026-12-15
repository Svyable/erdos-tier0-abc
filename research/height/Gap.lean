import FermatRows

set_option autoImplicit false
set_option warningAsError true
namespace Tier0.FermatRows.Height
open Finset

/-- Two orientations from the determinant ideal, evaluated at (1,b,b+1). -/
def pair (b : ℤ) (p : ℕ) (u v : ℤ) :=
  u * row p 1 b (b+1) + v * row p 1 (b+1) b

def F (p : ℕ) (x : ℤ) := -wr p 1 x

theorem clear_F {p : ℕ} (hp : p.Prime) (x : ℤ) :
    (p:ℤ) * F p x = x^p - x := by
  unfold F
  rw [mul_neg, clear_wr hp, one_pow, one_mul]
  have he : x ^ p = x^(p-1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
  rw [he]
  ring

theorem adjacent {x : ℤ} (hx : 1 ≤ x) (m : ℕ) :
    ((m:ℤ)+1) * x^m ≤ (x+1)^(m+1)-x^(m+1) ∧
    (x+1)^(m+1)-x^(m+1) ≤ ((m:ℤ)+1) * (x+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    have lo := mul_le_mul_of_nonneg_right ih.1 (by omega : 0 ≤ x)
    have hi := mul_le_mul_of_nonneg_right ih.2 (by omega : 0 ≤ x+1)
    have cmp := pow_le_pow_left₀ (by omega : 0 ≤ x) (by omega : x ≤ x+1) (m+1)
    rw [pow_succ (x+1) (m+1),pow_succ x (m+1)]
    constructor
    · rw [pow_succ x m] at lo cmp ⊢
      linarith only [lo,cmp]
    · rw [pow_succ (x+1) m] at hi cmp ⊢
      linarith only [hi,cmp]

theorem power_control {x : ℤ} (hx : 1 ≤ x) {m : ℕ} (hm : 2*(m:ℤ) ≤ x) :
    (x+1)^m ≤ 2*x^m := by
  cases m with
  | zero => simp
  | succ m =>
    have h := (adjacent hx m).2
    push_cast at hm
    have ht := mul_le_mul_of_nonneg_right (by omega : 2*((m:ℤ)+1) ≤ x+1)
      (by positivity : 0 ≤ (x+1)^m)
    rw [pow_succ (x+1)] at h ⊢
    linarith only [ht,h]

theorem jump {p : ℕ} (hp : p.Prime) {b : ℤ} (hb : 2*(p:ℤ) ≤ b) :
    b^(p-1) ≤ 2*(F p (b+1) - F p b) ∧
    F p (b+1) - F p b ≤ 2*b^(p-1) := by
  have hp2 := hp.two_le
  have hb1 : 1 ≤ b := by omega
  have hpp : 0 < (p:ℤ) := by omega
  have h1 : 1 ≤ b^(p-1) := one_le_pow₀ hb1
  have hj := adjacent hb1 (p-1)
  rw [Nat.sub_add_cancel hp.one_lt.le,show ((p-1:ℕ):ℤ)+1 = p by omega] at hj
  have hc := power_control hb1 (by omega : 2*((p-1:ℕ):ℤ) ≤ b)
  have he : (p:ℤ) * (F p (b+1)-F p b) = (b+1)^p - b^p - 1 := by
    rw [mul_sub,clear_F hp,clear_F hp]
    ring
  constructor
  · apply le_of_mul_le_mul_left _ hpp
    have hh := mul_le_mul_of_nonneg_left h1 hpp.le
    linarith only [he,hj.1,hh,show (2:ℤ) ≤ p by omega]
  · apply le_of_mul_le_mul_left _ hpp
    linarith only [he,hj.2,mul_le_mul_of_nonneg_left hc hpp.le]

/-- Small integer coefficients cannot nearly cancel the largest pair.
    If they cancel the common leading term, the discrete jump remains. -/
theorem top_pair {b H u v : ℤ} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hH : 1 ≤ H) (hb : 16 * (p:ℤ) * H ≤ b) (hv : |v| ≤ H)
    (hne : u ≠ 0 ∨ v ≠ 0) :
    b^(p-1) ≤ 2 * |pair b p u v| := by
  have hpH := mul_le_mul_of_nonneg_left hH (by omega : 0 ≤ (p:ℤ))
  have hb2 : 2*(p:ℤ) ≤ b := by linarith
  have hb1 : 1 ≤ b := by omega
  have hp0 : 0 < (p:ℤ) := by omega
  have hB : 1 ≤ b^(p-1) := one_le_pow₀ hb1
  let D := F p (b+1) - F p b
  have hd : b^(p-1) ≤ 2 * D ∧ D ≤ 2 * b^(p-1) := jump hp hb2
  have hd0 : 0 ≤ D := by linarith only [hd.1,hB]
  have he : pair b p u v = -((u+v) * F p b + v * D) := by
    simp only [D, F, pair, row, if_neg (show p ≠ 2 by omega)]
    ring
  rw [he,abs_neg]
  by_cases hz : u + v = 0
  · have hv1 := Int.one_le_abs (by omega : v ≠ 0)
    rw [hz,zero_mul,zero_add,abs_mul,abs_of_nonneg hd0]
    linarith only [hd.1,mul_le_mul_of_nonneg_right hv1 hd0]
  have hf : (2*H+1)*b^(p-1) ≤ F p b := by
    apply le_of_mul_le_mul_left _ hp0
    rw [clear_F hp]
    have hpow : b ≤ b^(p-1) := le_self_pow₀ hb1 (by omega)
    have htop : (p:ℤ) * (2*H+1) + 1 ≤ b := by linarith
    have ht := mul_le_mul_of_nonneg_right htop (by omega : 0 ≤ b^(p-1))
    have heq : b * b^(p-1) = b^p := by
      rw [← pow_succ',Nat.sub_add_cancel hp.one_lt.le]
    rw [heq] at ht
    linarith only [ht,hpow]
  have hl : (2*H+1)*b^(p-1) ≤ |(u+v)*F p b| := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right (Int.one_le_abs hz) (abs_nonneg (F p b))
    linarith only [hf,this,le_abs_self (F p b)]
  have hu : |v*D| ≤ H*(2*b^(p-1)) := by
    rw [abs_mul,abs_of_nonneg hd0]
    exact mul_le_mul hv hd.2 hd0 (by omega)
  have tri := abs_sub ((u+v)*F p b + v*D) (v*D)
  rw [add_sub_cancel_right] at tri
  linarith only [tri,hl,hu,hB]

#print axioms clear_F
#print axioms adjacent
#print axioms power_control
#print axioms jump
#print axioms top_pair
end Tier0.FermatRows.Height
