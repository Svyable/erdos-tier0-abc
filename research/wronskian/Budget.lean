import Ceiling
import OrderBound

set_option autoImplicit false
set_option warningAsError true

namespace Tier0.FermatRows
open Finset Real
open scoped Classical

theorem near_power {k n : ℕ} (hk : 0<k) (hn : 0<n) :
    1 < (2^k : ℕ)^n := pow_gt (pow_gt (by decide) hk) hn

theorem cheap_radical {k n : ℕ} (hk : 0<k) (hn : 0<n) :
    let c := (2^k : ℕ)^n
    rad (1*(c-1)*c) ≤ 2*c := by
  dsimp only
  rw [one_mul,mul_comm,← pow_mul]
  have hkn := Nat.mul_pos hk hn
  rw [rad_two_pow_mul_odd hkn.ne' (odd_two_pow_sub_one hkn)]
  have h := pow_gt (show 1<(2:ℕ) by decide) hkn
  exact Nat.mul_le_mul_left _ ((Nat.le_of_dvd (by omega : 0<2^(k*n)-1)
    (Nat.prod_primeFactors_dvd _)).trans (Nat.sub_le _ _))

/-- Only primes of the actual triple count, even if P is infinite. -/
theorem cost_bound {k n r : ℕ} (hk : 0<k) (hn : 0<n) (P : ℕ → Prop)
    (hs : (support P (1*((2^k)^n-1)*(2^k)^n)).card ≤ r) :
    log (cost P (1*((2^k)^n-1)*(2^k)^n)) ≤
      (r:ℝ) * ((n.totient:ℝ) * ((k:ℝ)*log 2) + 2^n + log 2) := by
  let c := (2^k:ℕ)^n
  let s := support P (1*(c-1)*c)
  let b := (n.totient:ℝ) * ((k:ℝ)*log 2) + 2^n + log 2
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hpos : 0 ≤ (n.totient:ℝ) * ((k:ℝ)*log 2) + 2^n := by positivity
  have hbound (p : ℕ) (hp : p ∈ s) : log p ≤ b := by
    have hmem := (mem_filter.mp hp).1
    have hq := Nat.prime_of_mem_primeFactors hmem
    have hd : p ∣ (c-1)*c := by simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hmem
    rcases hq.dvd_mul.mp hd with hm|hm
    · have hpc : p ∈ (c-1).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq,hm,by have : 1<c := near_power hk hn; omega⟩
      have hl := smooth_minus_one (pow_gt (show 1<(2:ℕ) by decide) hk) hn hpc
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hl
      exact hl.trans (le_add_of_nonneg_right hlog.le)
    · have hd2 : p ∣ 2 := hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hm)
      have he := (Nat.dvd_prime Nat.prime_two).mp hd2 |>.resolve_left hq.ne_one
      rw [he,Nat.cast_ofNat]
      exact le_add_of_nonneg_left hpos
  change log (↑(∏ p ∈ s, p : ℕ) : ℝ) ≤ (r:ℝ)*b
  rw [Nat.cast_prod,log_prod (by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero)]
  apply (sum_le_sum hbound).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (s.card:ℝ) ≤ r) (add_nonneg hpos hlog.le)

theorem log_budget {k n r : ℕ} {ε K : ℝ} (hk : 0<k) (hn : 0<n)
    (hε : 0≤ε) (hK : 0<K) (P : ℕ → Prop)
    (hs : (support P (1*((2^k)^n-1)*(2^k)^n)).card ≤ r)
    (hu : Ceiling P 1 ((2^k)^n-1) ((2^k)^n) ε K) :
    ((1-ε)*n - (r:ℝ)*n.totient) * log 2 * k ≤
      log K + r*(2^n + log 2) + ε*log 2 := by
  let c := (2^k:ℕ)^n
  let t := 1*(c-1)*c
  have hc : 1<c := near_power hk hn
  have h : (c:ℝ) ≤ K * (cost P t : ℝ) * (rad t:ℝ)^ε :=
    necessary (by decide) (by omega : 0<c-1) (by omega : 1+(c-1)=c) hu
  have ht : 0<t := by
    have : 0<c-1 := by omega
    unfold t; positivity
  have hr : (0:ℝ)<rad t := by exact_mod_cast (rad_pos (n:=t))
  have hcost : 0 < cost P t := Nat.pos_of_dvd_of_pos (cost_dvd P t) ht
  have hc' : (0:ℝ)<c := by exact_mod_cast (show 0<c by omega)
  have hl := log_le_log hc' h
  rw [log_mul (by positivity) (by positivity),log_mul hK.ne' (by positivity),log_rpow hr] at hl
  have hrad := log_le_log hr (show (rad t:ℝ) ≤ 2*c by exact_mod_cast cheap_radical hk hn)
  rw [log_mul (by norm_num) hc'.ne'] at hrad
  have he : log (c:ℝ) = n * ((k:ℝ)*log 2) := by
    unfold c
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat, log_pow,log_pow]
  have hb : log (cost P t) ≤ (r:ℝ) * ((n.totient:ℝ) * ((k:ℝ)*log 2) + 2^n + log 2) :=
    cost_bound hk hn P hs
  rw [he] at hrad hl
  linarith only [hl,hb,mul_le_mul_of_nonneg_left hrad hε]

#print axioms near_power
#print axioms cheap_radical
#print axioms cost_bound
#print axioms log_budget
end Tier0.FermatRows
