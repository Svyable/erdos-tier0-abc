import PadeGap
import Mathlib.GroupTheory.OrderOfElement
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

namespace Tier0.FermatRows.Height.Pade

theorem cast_one {p x : ℕ} (hx : 1 ≤ x) :
    p ∣ x-1 ↔ (x:ZMod p) = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hx,Nat.cast_one,sub_eq_zero]

theorem dyadic_order {p x k : ℕ} (hp : p.Prime) (hx : 1 < x)
    (hd : p ∣ x^(2^k)-1) :
    ∃ d ≤ k, 2^d ∣ p-1 ∧ ∀ i : ℕ, d ≤ i ↔ p ∣ x^(2^i)-1 := by
  have hpow (i : ℕ) : 1 ≤ x^(2^i) := Nat.one_le_pow _ _ (by omega)
  have h0 : (x:ZMod p)^(2^k:ℕ) = 1 := by
    rw [← Nat.cast_pow]
    exact (cast_one (hpow k)).mp hd
  obtain ⟨d,hdk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h0)
  have hF : (x:ZMod p)^p = (x:ZMod p) := by
    have : Fact p.Prime := ⟨hp⟩
    exact map_natCast (frobenius (ZMod p) p) x
  have hp1 := hp.two_le
  have h1 : (x:ZMod p)^(p-1) = 1 := by
    have e : (x:ZMod p)^(p-1) * x = x := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p),hF]
    calc
      _ = (x:ZMod p)^(p-1) * ((x:ZMod p) * x^(2^k-1:ℕ)) := by
        rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ 2^k by exact Nat.one_le_pow _ _ (by decide)),h0,mul_one]
      _ = 1 := by
        rw [← mul_assoc,e,← pow_succ',Nat.sub_add_cancel (show 1 ≤ 2^k by exact Nat.one_le_pow _ _ (by decide)),h0]
  refine ⟨d,hdk,he ▸ orderOf_dvd_of_pow_eq_one h1,fun i => ?_⟩
  rw [cast_one (hpow i),Nat.cast_pow,← orderOf_dvd_iff_pow_eq_one,he]
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).symm

/-- Beyond a fixed cutoff, every prime index in the triple has the same
    residue mod 2^r, uniformly as k varies. -/
theorem congruent {p n k r : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p ∣ ((2^n)^(2^k)-1)*(2^n)^(2^k)) (hl : (2^n)^(2^r) < p) :
    2^r ∣ p-1 := by
  have hx : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
  have ht : 1 < (2^n:ℕ)^(2^r) := one_lt_pow₀ hx (by positivity)
  rcases hp.dvd_mul.mp hd with h|h
  · obtain ⟨d,_,he,hw⟩ := dyadic_order hp hx h
    have hr : r < d := by
      by_contra! er
      have := Nat.le_of_dvd (show 0 < (2^n:ℕ)^(2^r)-1 by omega) ((hw r).mp er)
      omega
    exact dvd_trans (pow_dvd_pow 2 hr.le) he
  · have := Nat.le_of_dvd (by decide : 0<2) (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h))
    omega

theorem big_factor {n k : ℕ} (hn : 0<n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (2^n)^(2^(k+1))-1 ∧ 2^(k+1) < p := by
  let x := (2:ℕ)^n
  let y := x^(2^k)
  have hx : 1 < x := one_lt_pow₀ (by decide) hn.ne'
  have hy : 1 < y := one_lt_pow₀ hx (by positivity)
  obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd (show y+1 ≠ 1 by omega)
  have hd : p ∣ x^(2^(k+1))-1 := by
    rw [pow_succ 2 k,pow_mul]
    change p ∣ y^2-1
    have hsq : y^2-1 = (y+1)*(y-1) := by
      rw [Nat.mul_sub, mul_one, sq,add_mul,one_mul]
      omega
    rw [hsq]
    exact dvd_mul_of_dvd_left h _
  obtain ⟨d,hdk,he,hw⟩ := dyadic_order hp hx hd
  have hd' : d = k+1 := by
    by_contra hne
    have h₁ : p ∣ y-1 := (hw k).mp (by omega)
    have h₂ : p ∣ 2 := by
      have := Nat.dvd_sub h h₁
      rwa [show y+1-(y-1) = 2 by omega] at this
    have h₃ : p ∣ y := by
      have hp2 := hp.two_le
      have hple := Nat.le_of_dvd (by decide : 0 < 2) h₂
      have hp' : p = 2 := by omega
      rw [hp']
      exact dvd_pow (dvd_pow (dvd_refl 2) hn.ne') (by positivity)
    have h₄ := Nat.dvd_sub h h₃
    rw [Nat.add_sub_cancel_left] at h₄
    exact hp.not_dvd_one h₄
  rw [hd'] at he
  have hp' := hp.two_le
  exact ⟨p,hp,hd,by have := Nat.le_of_dvd (show 0 < p-1 by omega) he; omega⟩

#print axioms cast_one
#print axioms dyadic_order
#print axioms congruent
#print axioms big_factor
end Tier0.FermatRows.Height.Pade
