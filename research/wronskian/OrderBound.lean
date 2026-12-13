import Layers

set_option autoImplicit false
set_option warningAsError true

namespace Tier0.FermatRows
open Finset Real

theorem log_gap {x m : ℕ} (hx : 1<x) (hm : 0<m) :
    |log (↑(x^m-1 : ℕ) : ℝ) - (m:ℝ)*log x| ≤ 1 := by
  have hh := pow_gt hx hm
  have hi : (0:ℝ) < ↑(x^m-1 : ℕ) := by exact_mod_cast (show 0<x^m-1 by omega)
  have h₁ : (↑(x^m-1 : ℕ) : ℝ) ≤ (x:ℝ)^m := by exact_mod_cast (Nat.sub_le (x^m) 1)
  have h₂ : (x:ℝ)^m ≤ 2 * (↑(x^m-1 : ℕ) : ℝ) := by
    exact_mod_cast (show x^m ≤ 2*(x^m-1) by omega)
  have hu := Real.log_le_log hi h₁
  have hl := Real.log_le_log (hi.trans_le h₁) h₂
  rw [Real.log_pow] at hu
  rw [Real.log_mul (by norm_num) hi.ne', Real.log_pow] at hl
  rw [abs_le]
  constructor <;> linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem layer_error {x n : ℕ} (hx : 1<x) (hn : 0<n)
    (m : ℕ) (hm : m ∈ n.divisors) :
    |layer x n m - (m.totient:ℝ)*log x| ≤ 2^m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let f := fun d : ℕ => layer x n d - (d.totient:ℝ)*log x
    have hmp := Nat.pos_of_mem_divisors hm
    have hsum : |∑ d ∈ m.divisors, f d| ≤ 1 := by
      simp only [f, sum_sub_distrib, layer_total hx hn hm, ← sum_mul, ← Nat.cast_sum, Nat.sum_totient]
      exact log_gap hx hmp
    have small (d : ℕ) (hd : d ∈ m.divisors.erase m) : d<m := by
      obtain ⟨hne,hdm⟩ := mem_erase.mp hd
      exact lt_of_le_of_ne (Nat.le_of_dvd hmp (Nat.dvd_of_mem_divisors hdm)) hne
    have rest : |∑ d ∈ m.divisors.erase m, f d| ≤ ∑ d ∈ range m, (2:ℝ)^d := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (show m.divisors.erase m ⊆ range m from fun d hd => mem_range.mpr (small d hd))
        (fun i _ _ => by positivity))
      exact sum_le_sum fun d hd => ih d (small d hd)
        (Nat.divisors_subset_of_dvd hn.ne' (Nat.dvd_of_mem_divisors hm) (mem_erase.mp hd).2)
    have geom (t : ℕ) : (∑ d ∈ range t, (2:ℝ)^d) + 1 = 2^t := by
      induction t with
      | zero => simp
      | succ t h => rw [sum_range_succ, pow_succ]; linarith
    rw [← sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨dvd_refl m,hmp.ne'⟩), abs_le] at hsum
    change |f m| ≤ _
    rw [abs_le] at rest ⊢
    constructor <;> linarith [geom m]

/-- A bound on every prime factor, without importing cyclotomic polynomials. -/
theorem smooth_minus_one {x n p : ℕ} (hx : 1<x) (hn : 0<n)
    (hp : p ∈ (x^n-1).primeFactors) :
    log p ≤ (n.totient:ℝ)*log x + 2^n := by
  let d := orderOf (x : ZMod (p^(0+1)))
  have hd : d ∈ n.divisors := by
    apply (layer_order hx hn (Nat.prime_of_mem_primeFactors hp)).mpr
    exact (Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization
      (Nat.mem_primeFactors.mp hp).2.2 |>.mp (by simpa using Nat.dvd_of_mem_primeFactors hp)
  have he := (abs_le.mp (layer_error hx hn d hd)).2
  have hdv := Nat.dvd_of_mem_divisors hd
  have hφ := Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd hdv)
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hφ) (Real.log_natCast_nonneg x)
  have h₂ := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_of_dvd hn hdv)
  exact (log_le_layer hp).trans (show layer x n d ≤ _ by linarith)

#print axioms log_gap
#print axioms layer_error
#print axioms smooth_minus_one
end Tier0.FermatRows
