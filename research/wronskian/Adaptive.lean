import Budget
import Thin

set_option autoImplicit false
set_option warningAsError true

namespace Tier0.FermatRows
open Real

/-- One exponent n works against every constant K and every choice
of primes made after inspecting the triple. Only contributing primes
count. Arbitrary integer coefficients are allowed. -/
theorem adaptive_obstruction (r : ℕ) {ε : ℝ} (hε : 0≤ε) (he : ε<1) :
    ∃ n : ℕ, 0<n ∧ ∀ K : ℝ, 0<K → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let c := (2^k:ℕ)^n
      1<c ∧ ∀ P : ℕ → Prop, (support P (1*(c-1)*c)).card ≤ r →
        ¬ Ceiling P 1 (c-1) c ε K := by
  have h : 0 < 1-ε := sub_pos.mpr he
  obtain ⟨n,hn,ht⟩ := thin (((r:ℝ)+1)/(1-ε)) (by positivity)
  have hφ : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  rw [div_mul_eq_mul_div, div_lt_iff₀ h] at ht
  let D := ((1-ε)*n - (r:ℝ)*n.totient)*log 2
  have hd : 0<D := mul_pos (by linarith only [ht,hφ]) (log_pos (by norm_num))
  refine ⟨n,hn,fun K hK => ?_⟩
  let E := log K + r*(2^n + log 2) + ε*log 2
  obtain ⟨m,hm⟩ := exists_nat_gt (E/D)
  refine ⟨m+1,fun k hk => ⟨near_power (by omega : 0<k) hn, fun P hs hu => ?_⟩⟩
  have hu' : D*k ≤ E := log_budget (by omega : 0<k) hn hε hK P hs hu
  have hk' : E/D < k := hm.trans_le (by exact_mod_cast (show m≤k by omega))
  exact (not_lt.mpr hu') (by rw [mul_comm]; exact (div_lt_iff₀ hd).mp hk')

#print axioms adaptive_obstruction
end Tier0.FermatRows
