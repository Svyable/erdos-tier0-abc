import Range
import OrderBound
import Thin

set_option autoImplicit false
set_option warningAsError true
namespace Tier0.FermatRows.Height
open Finset Real

def radProd (m : ℕ) := ∏ q ∈ m.primeFactors, q

theorem pow_two {k n : ℕ} (hk : 0<k) (hn : 0<n) :
    1 < (2^k:ℕ)^n := pow_gt (pow_gt (by decide) hk) hn

theorem factor_choice {k n p : ℕ} (hp : p.Prime) (hd : p ∣ ((2^k)^n-1)*(2^k)^n) :
    p ∣ (2^k)^n-1 ∨ p = 2 := by
  rcases hp.dvd_mul.mp hd with h|h
  · exact Or.inl h
  · exact Or.inr (((Nat.dvd_prime Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h))).resolve_left hp.ne_one)

theorem rad_cap {k n : ℕ} (hk : 0<k) (hn : 0<n) :
    let c := (2^k:ℕ)^n
    radProd ((c-1)*c) ≤ 2*c := by
  let c := (2^k:ℕ)^n
  have hc : 1 < c := pow_two hk hn
  have ht : 0 < (c-1)*2 := by omega
  have hs : ((c-1)*c).primeFactors ⊆ ((c-1)*2).primeFactors := by
    intro p h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    refine Nat.mem_primeFactors.mpr ⟨hp,?_,ht.ne'⟩
    rcases factor_choice hp hd with h'|he
    · exact dvd_mul_of_dvd_left h' _
    · rw [he]; exact dvd_mul_left _ _
  have hd : radProd ((c-1)*c) ∣ (c-1)*2 :=
    (prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hs).trans (Nat.prod_primeFactors_dvd _)
  exact (Nat.le_of_dvd ht hd).trans (by dsimp [c] at *; omega)

theorem log_pow_two (k n : ℕ) :
    log (↑((2^k:ℕ)^n) : ℝ) = n*((k:ℝ)*log 2) := by
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,log_pow,log_pow]

theorem log_height {k n : ℕ} (hk : 0<k) (hn : 0<n)
    {s : Finset ℕ} {u v : ℕ → ℤ} {H : ℤ}
    (hs : Active s u v H) (hH : 1 ≤ H)
    (hd : ∀ p ∈ s, p ∣ ((2^k)^n-1)*(2^k)^n)
    (hw : total (↑((2^k:ℕ)^n-1):ℤ) s u v ≠ 0)
    (hshort : 6*|total (↑((2^k:ℕ)^n-1):ℤ) s u v| <
      (↑((2^k:ℕ)^n-1):ℤ) * ((↑((2^k:ℕ)^n-1):ℤ)+1)) :
    n*((k:ℝ)*log 2) ≤ log 16 + (n.totient:ℝ)*((k:ℝ)*log 2) + 2^n + log H := by
  let c := (2^k:ℕ)^n
  have hc : 1 < c := pow_two hk hn
  have hb : 1 ≤ (↑(c-1) : ℤ) := by omega
  obtain ⟨p,hp,h5,hcost⟩ := height_or_index hs hH hb hw hshort
  have hp' := (hs p hp).1
  have hm : p ∣ c-1 := (factor_choice hp' (hd p hp)).resolve_right (by omega)
  have hl := smooth_minus_one (pow_gt (show 1<(2:ℕ) by decide) hk) hn
    (Nat.mem_primeFactors.mpr ⟨hp',hm,by omega⟩)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at hl
  have hci : (c:ℤ) ≤ 16*(p:ℤ)*H := by omega
  have hcr : (c:ℝ) ≤ 16*(p:ℝ)*(H:ℝ) := by exact_mod_cast hci
  have hpp : (0:ℝ)<p := by exact_mod_cast hp'.pos
  have hh : (0:ℝ)<H := by exact_mod_cast (show 0<H by omega)
  have he := log_le_log (by exact_mod_cast (show 0<c by omega) : (0:ℝ)<c) hcr
  rw [log_mul (by positivity) hh.ne',log_mul (by norm_num) hpp.ne',log_pow_two] at he
  linarith only [hl,he]

/-- The ceiling test below is the actual product of distinct prime
    factors with real exponent. There is no support-count restriction. -/
def Cheap (c : ℕ) (ε K : ℝ) (s : Finset ℕ) (u v : ℕ → ℤ) : Prop :=
  let w := total (↑(c-1):ℤ) s u v
  w ≠ 0 ∧ (w.natAbs:ℝ) ≤ K*(↑(c-1):ℝ)*(radProd ((c-1)*c):ℝ)^ε

theorem small_threshold {k n : ℕ} {ε K : ℝ} (hk : 0<k) (hn : 0<n)
    (hε : 0≤ε) (hK : 0<K)
    (hfar : log (6*K) + ε*log 2 < (1-ε)*n*log 2*k)
    {s : Finset ℕ} {u v : ℕ → ℤ} (hw : Cheap ((2^k:ℕ)^n) ε K s u v) :
    let b := (↑((2^k:ℕ)^n-1):ℤ)
    6*|total b s u v| < b*(b+1) := by
  let c := (2^k:ℕ)^n
  let b := c-1
  have hc : 1 < c := pow_two hk hn
  have hc' : 0 < (c:ℝ) := by exact_mod_cast (show 0<c by omega)
  have hb : 0 < (b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have hu : 6*K*(2*(c:ℝ))^ε < c := by
    apply (log_lt_log_iff (by positivity) hc').mp
    rw [log_mul (by positivity) (by positivity),log_rpow (by positivity),
      log_mul (by norm_num) hc'.ne',log_pow_two]
    linarith only [hfar]
  have hr : (radProd (b*c):ℝ)^ε ≤ (2*(c:ℝ))^ε :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast rad_cap hk hn) hε
  have hl := hw.2.trans (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ K*(b:ℝ)))
  have hv : 6*((total (b:ℤ) s u v).natAbs:ℝ) < (b:ℝ)*c := by
    linarith only [hl,mul_lt_mul_of_pos_left hu hb]
  have ht : 6*(total (b:ℤ) s u v).natAbs < b*c := by exact_mod_cast hv
  have ht' : (6:ℤ)*(↑(total (b:ℤ) s u v).natAbs:ℤ) < (b:ℤ)*c := by exact_mod_cast ht
  rw [Int.natCast_natAbs,show (c:ℤ) = (b:ℤ)+1 by omega] at ht'
  exact ht'

/-- The unconditional floor applies below one sixth of the full
    product. There is no need to assume any abc bound. -/
def Floor (c : ℕ) (η : ℝ) : Prop :=
  ∀ (s : Finset ℕ) (u v : ℕ → ℤ) (H : ℤ),
    Active s u v H → 1 ≤ H → (∀ p ∈ s, p ∣ (c-1)*c) →
    let b := (↑(c-1):ℤ)
    total b s u v ≠ 0 → 6 * |total b s u v| < b*(b+1) →
    (c:ℝ)^(1-η) < H

theorem floor_family {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, 0<n ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, Floor ((2^k:ℕ)^n) η := by
  obtain ⟨n,hn,hthin⟩ := thin (1/η) (by positivity)
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ hη] at hthin
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have D : 0 < ((n:ℝ)*η-n.totient)*log 2 := mul_pos (sub_pos.mpr hthin) hlog
  obtain ⟨d,hd⟩ := exists_nat_gt ((log 16+2^n)/(((n:ℝ)*η-n.totient)*log 2))
  refine ⟨n,hn,d+1,fun k hk s u v H hs hH ht hw hshort => ?_⟩
  have h₁ := (div_lt_iff₀ D).mp (hd.trans_le (by exact_mod_cast (show d ≤ k by omega) : (d:ℝ) ≤ k))
  have hl := log_height (by omega : 0<k) hn hs hH ht hw hshort
  have hh : (0:ℝ) < H := by exact_mod_cast (show 0<H by omega)
  apply (log_lt_log_iff (by positivity) hh).mp
  rw [log_rpow (by positivity), log_pow_two]
  linarith only [h₁,hl]

/-- For every positive η the exponent n is fixed before ε and K.
    All prime factors of the triple are allowed. -/
theorem full_support {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, 0<n ∧ ∀ ε K : ℝ, 0 ≤ ε → ε < 1 → 0 < K →
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let c := (2^k:ℕ)^n
      1 < c ∧ ∀ (s : Finset ℕ) (u v : ℕ → ℤ) (H : ℤ),
        Active s u v H → 1 ≤ H → (∀ p ∈ s, p ∣ (c-1)*c) →
        Cheap c ε K s u v → (c:ℝ)^(1-η) < H := by
  obtain ⟨n,hn,d,hh⟩ := floor_family hη
  refine ⟨n,hn,fun ε K hε he hK => ?_⟩
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have E : 0 < (1-ε)*(n:ℝ)*log 2 := mul_pos (mul_pos (sub_pos.mpr he) (by positivity)) hlog
  obtain ⟨e,he'⟩ := exists_nat_gt ((log (6*K)+ε*log 2)/((1-ε)*(n:ℝ)*log 2))
  refine ⟨d+e+1,fun k hk => ?_⟩
  have hk' : 0 < k := by omega
  have h₂ := (div_lt_iff₀ E).mp (he'.trans_le (by exact_mod_cast (show e ≤ k by omega) : (e:ℝ) ≤ k))
  rw [mul_comm (k:ℝ)] at h₂
  refine ⟨pow_two hk' hn,fun s u v H hs hH ht hw => ?_⟩
  exact hh k (by omega) s u v H hs hH ht hw.1 (small_threshold hk' hn hε hK h₂ hw)

#print axioms floor_family
#print axioms pow_two
#print axioms factor_choice
#print axioms rad_cap
#print axioms log_pow_two
#print axioms log_height
#print axioms small_threshold
#print axioms full_support
end Tier0.FermatRows.Height
