import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.PrimeFin

set_option autoImplicit false
set_option warningAsError true

namespace Tier0.FermatRows

def delta (p : ℕ) (x : ℤ) : ℤ := (x - x^p) / (p : ℤ)

def wr (p : ℕ) (x y : ℤ) : ℤ := x * delta p y - y * delta p x

theorem clear_delta {p : ℕ} (hp : p.Prime) (x : ℤ) :
    (p : ℤ) * delta p x = x - x^p := by
  have : Fact p.Prime := ⟨hp⟩
  apply Int.mul_ediv_cancel_of_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero.mpr (map_intCast (frobenius (ZMod p) p) x).symm

theorem clear_wr {p : ℕ} (hp : p.Prime) (x y : ℤ) :
    (p : ℤ) * wr p x y = x*y*(x^(p-1) - y^(p-1)) := by
  have h (a : ℤ) : a^p = a^(p-1)*a := by rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
  unfold wr
  rw [mul_sub, mul_left_comm (p : ℤ) x, mul_left_comm (p : ℤ) y,
    clear_delta hp, clear_delta hp, h x, h y]
  ring

theorem wr_three (x y : ℤ) : 3 * wr 3 x y = x*y*(x+y)*(x-y) := by
  have h := clear_wr Nat.prime_three x y
  norm_num at h
  rw [h]
  ring

/-- The correction at 2 is essential. Odd rows are the raw Wronskians. -/
def row (p : ℕ) (x y z : ℤ) : ℤ :=
  if p = 2 then z * wr p x y else wr p x y

/-- Both orientations needed below have z dividing x+y or x-y. -/
theorem row_factor {p : ℕ} (hp : p.Prime) {x y z : ℤ}
    (hz : z ∣ x+y ∨ z ∣ x-y) :
    ∃ k : ℤ, (p : ℤ)*row p x y z = x*y*z*k ∧
      (p = 2 ∨ x^(p-1) - y^(p-1) = z*k) := by
  by_cases ht : p = 2
  · refine ⟨x^(p-1) - y^(p-1), ?_, Or.inl ht⟩
    rw [row, if_pos ht, mul_left_comm, clear_wr hp]
    ring
  have hd : z ∣ x^(p-1) - y^(p-1) := by
    rcases hz with h|h
    · have he : Even (p-1) := by
        obtain ⟨t,ht'⟩ := hp.odd_of_ne_two ht
        exact ⟨t, by omega⟩
      have hdiv := sub_dvd_pow_sub_pow x (-y) (p-1)
      rw [sub_neg_eq_add, he.neg_pow] at hdiv
      exact h.trans hdiv
    · exact h.trans (sub_dvd_pow_sub_pow x y (p-1))
  obtain ⟨k,hk⟩ := hd
  refine ⟨k, ?_, Or.inr hk⟩
  rw [row, if_neg ht, clear_wr hp, hk]
  ring

theorem diff_unit {p x y : ℕ} (hp : p.Prime) (hxy : x.Coprime y)
    (hd : p ∣ x*y) : ¬ (p : ℤ) ∣ (x : ℤ)^(p-1) - (y : ℤ)^(p-1) := by
  have hpow (n : ℕ) : (p : ℤ) ∣ (n : ℤ)^(p-1) ↔ p ∣ n := by
    rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
    exact ⟨hp.dvd_of_dvd_pow, fun h => h.pow (by have := hp.one_lt; omega)⟩
  intro h
  have both : p ∣ x ∧ p ∣ y := by
    rcases hp.dvd_mul.mp hd with hx|hy
    · exact ⟨hx, (hpow y).mp ((dvd_sub_right ((hpow x).mpr hx)).mp h)⟩
    · exact ⟨(hpow x).mp ((dvd_sub_left ((hpow y).mpr hy)).mp h), hy⟩
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hxy both.1 both.2)

theorem row_unit {p x y : ℕ} (hp : p.Prime) (hxy : x.Coprime y)
    (hd : p ∣ x*y) {z : ℤ} (hz : z ∣ (x : ℤ)+y ∨ z ∣ (x : ℤ)-y) :
    ∃ k : ℤ, (p : ℤ)*row p x y z = (x : ℤ)*y*z*k ∧ ¬ (p : ℤ) ∣ k := by
  have hu := diff_unit hp hxy hd
  by_cases ht : p = 2
  · refine ⟨(x : ℤ)^(p-1) - (y : ℤ)^(p-1), ?_, hu⟩
    rw [row, if_pos ht, mul_left_comm, clear_wr hp]
    ring
  obtain ⟨k,hk,hk'⟩ := row_factor hp hz
  refine ⟨k,hk,fun h => hu ?_⟩
  rw [hk'.resolve_left ht]
  exact dvd_mul_of_dvd_right h z

#print axioms clear_delta
#print axioms clear_wr
#print axioms wr_three
#print axioms row_factor
#print axioms diff_unit
#print axioms row_unit
end Tier0.FermatRows
