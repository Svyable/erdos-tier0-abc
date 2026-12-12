import Obstruction
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

namespace Tier0.FermatRows.Height.Pade
open Real

/-- Uniformly bound every odd prime of the triple by a prescribed power
    of the endpoint. The exponent n stays fixed while k varies. -/
theorem smooth_budget (L : ℕ) (hL : 0<L) :
    ∃ n : ℕ, 0<n ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ p : ℕ, p.Prime → 2 < p →
      p ∣ ((2^n)^(2^k)-1)*(2^n)^(2^k) →
        (8*(p:ℤ))^L < (↑(((2^n:ℕ)^(2^k)-1):ℕ):ℤ) := by
  obtain ⟨n,hn,hthin⟩ := thin L (by positivity)
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hpos : 0 < ((n:ℝ) - L*(n.totient:ℝ))*log 2 := mul_pos (sub_pos.mpr hthin) hlog
  obtain ⟨d,hd⟩ := exists_nat_gt
    ((log 2 + L*(log 8 + (2:ℝ)^n))/(((n:ℝ)-L*(n.totient:ℝ))*log 2))
  refine ⟨n,hn,d,fun k hk p hp hp2 hdiv => ?_⟩
  have he : (2^n:ℕ)^(2^k) = (2^(2^k):ℕ)^n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [he] at hdiv ⊢
  let a : ℕ := 2^k
  have ha : 0<a := by unfold a; positivity
  have had : d ≤ a := hk.trans (Nat.lt_two_pow_self.le)
  have hc := pow_two ha hn
  have hm : p ∣ (2^a:ℕ)^n-1 := (factor_choice hp hdiv).resolve_right (by omega)
  have hl := smooth_minus_one (pow_gt (show 1<(2:ℕ) by decide) ha) hn
    (Nat.mem_primeFactors.mpr ⟨hp,hm,by omega⟩)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at hl
  have hfar := (div_lt_iff₀ hpos).mp (hd.trans_le
    (show (d:ℝ) ≤ (a:ℝ) by exact_mod_cast had))
  have hpp : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hlt : (2:ℝ)*(8*(p:ℝ))^L < (↑((2^a:ℕ)^n):ℝ) := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity),log_pow,
      Real.log_mul (by norm_num) hpp.ne',log_pow_two]
    linarith only [hfar,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (L:ℝ))]
  have hh : 2*(8*p)^L < (2^a:ℕ)^n := by exact_mod_cast hlt
  have hpp' : 0 < (8*p)^L := by positivity
  have ht : (8*p)^L < (2^a:ℕ)^n-1 := by omega
  rw [← Nat.cast_lt (α:=ℤ),Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at ht
  exact ht

#print axioms smooth_budget
end Tier0.FermatRows.Height.Pade
