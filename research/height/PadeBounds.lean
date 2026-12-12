import Pade
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000

namespace Tier0.FermatRows.Height.Pade

theorem grow {t : ℤ} (ht : 1 ≤ t) (a : ℕ) :
    t^(2*a+3) + (t-1)*(t-1)^(2*a+1) ≤ (t+1)^(2*a+3) := by
  rw [← pow_succ',show 2*a+1+1 = 2*a+2 by omega]
  have h₁ := pow_le_pow_left₀ (show 0 ≤ t-1 by omega) (show t-1 ≤ t by omega) (2*a+2)
  have h₂ := pow_le_pow_left₀ (show 0 ≤ t by omega) (show t ≤ t+1 by omega) (2*a+2)
  rw [pow_succ t (2*a+2),pow_succ (t+1) (2*a+2)]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (by omega : 0 ≤ t+1)]

theorem propagate {b x y z t : ℤ} {a p : ℕ} (hb : 1 ≤ b) (ht : 1 ≤ t)
    (h : 2*z = (2*b+1)*x-(t-1)*y)
    (hx : |x| * (b+1)^(a+2) ≤ t^(2*a+3)*(b+1)^p)
    (hy : |y| * (b+1)^(a+1) ≤ (t-1)^(2*a+1)*(b+1)^p) :
    |z| * (b+1)^(a+2) ≤ (t+1)^(2*a+3)*(b+1)^(p+1) := by
  have hz : 2*|z| ≤ 2*(b+1)*|x| + 2*(t-1)*|y| := by
    have hl := abs_sub ((2*b+1)*x) ((t-1)*y)
    rw [← h,abs_mul,abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2),
        abs_of_pos (by omega : 0<2*b+1),abs_of_nonneg (by omega : 0≤t-1)] at hl
    linarith only [hl,abs_nonneg x,mul_nonneg (by omega : 0 ≤ t-1) (abs_nonneg y)]
  have h₁ := mul_le_mul_of_nonneg_right hz (show 0 ≤ (b+1)^(a+2) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hx (show 0≤ b+1 by omega)
  have h₃ := mul_le_mul_of_nonneg_left hy (show 0≤ (b+1)*(t-1) from
    mul_nonneg (by omega) (by omega))
  have h₄ := mul_le_mul_of_nonneg_right (grow ht a) (show 0 ≤ (b+1)^(p+1) by positivity)
  rw [pow_succ _ (a+1)] at h₁ h₂ ⊢
  rw [pow_succ _ p] at h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄]

theorem error_bound {b : ℤ} (hb : 1 ≤ b) (p a : ℕ) :
    |err b p a| * (b+1)^(a+1) ≤ ((p:ℤ)+a+1)^(2*a+1)*(b+1)^p := by
  induction p generalizing a with
  | zero =>
    rw [init,abs_zero,zero_mul]
    positivity
  | succ p ih =>
    cases a with
    | zero =>
      have h := (adjacent hb p).2
      have hg : b^(p+1) ≤ (b+1)^(p+1) := pow_le_pow_left₀ (by omega) (by omega) _
      simp only [err, q,r,poly,mul_one, abs_of_nonpos (sub_nonpos.mpr hg),
        Nat.cast_zero,Nat.cast_succ,add_zero,mul_zero,zero_add,pow_one]
      have h₁ := mul_le_mul_of_nonneg_right h (show 0 ≤ b+1 by omega)
      have h₂ : 0 ≤ (b+1)^p*(b+1) := by positivity
      rw [pow_succ (b+1) p] at h₁ ⊢
      linarith only [h₁,h₂]
    | succ a =>
      have h := step b p a
      have h₁ := ih (a+1)
      have h₂ := ih a
      push_cast at h₁ ⊢
      have he : (p:ℤ)+1+(a+1)+1 = (p:ℤ)+(a+1)+1+1 := by ring
      rw [he,show 2*(a+1)+1=2*a+3 by omega]
      refine propagate (x:=err b p (a+1)) (y:=err b p a) (t:=(p:ℤ)+(a+1)+1) hb (by omega) ?_ ?_ ?_
      · exact h.trans (by ring)
      · rw [show 2*(a+1)+1=2*a+3 by omega] at h₁
        exact h₁
      · rw [show (p:ℤ)+(a+1)+1-1 = (p:ℤ)+a+1 by ring]
        exact h₂

theorem denom_bound {b : ℤ} (hb : 1 ≤ b) {p : ℕ} (hp : 1 ≤ p)
    (a : ℕ) (ha : a ≤ p) : |q b p a| ≤ (8*(p:ℤ)*b)^a := by
  have hp' : 1 ≤ (p:ℤ) := by omega
  have hb' : 0 < b := by omega
  have hpb : (p:ℤ) ≤ (p:ℤ)*b := by nlinarith
  induction a using Nat.twoStepInduction with
  | zero => simp [q,poly]
  | one =>
    simp only [q,poly,pow_one,abs_le]
    constructor <;> nlinarith
  | more m h₀ h₁ =>
    specialize h₀ (by omega)
    specialize h₁ (by omega)
    have hrec : q b p (m+2) = (2*(m:ℤ)+3)*(2*b+1)*q b p (m+1) +
        ((p:ℤ)^2-((m:ℤ)+1)^2)*q b p m := by unfold q; rw [poly.eq_3]
    have hu : 0 ≤ (p:ℤ)^2-((m:ℤ)+1)^2 := by
      have hlt : (m:ℤ)+1 ≤ p := by omega
      nlinarith
    have hx : (2*(m:ℤ)+3)*(2*b+1) ≤ 6*p*b := by
      have h₁' : 2*(m:ℤ)+3 ≤ 2*p := by omega
      have := mul_le_mul_of_nonneg_right h₁' (by omega : 0≤2*b+1)
      linarith
    have hy : (p:ℤ)^2-((m:ℤ)+1)^2 ≤ (p*b)^2 := by nlinarith
    rw [hrec]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul _ (q b p m),abs_of_nonneg hu,abs_of_pos
      (show 0 < (2*(m:ℤ)+3)*(2*b+1) by positivity)]
    refine (add_le_add (mul_le_mul hx h₁ (abs_nonneg _) (by positivity))
      (mul_le_mul hy h₀ (abs_nonneg _) (by positivity))).trans ?_
    rw [pow_succ _ (m+1),pow_succ _ m]
    have hz : 0 ≤ (p:ℤ)^2*b^2*(8*p*b)^m := by positivity
    linarith only [hz]

#print axioms grow
#print axioms propagate
#print axioms error_bound
#print axioms denom_bound
end Tier0.FermatRows.Height.Pade
