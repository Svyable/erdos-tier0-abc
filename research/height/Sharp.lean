import Range
set_option autoImplicit false
set_option warningAsError true

namespace Tier0.FermatRows.Height
open Finset

def left (t : ℤ) (p : ℕ) := if p = 3 then 19*t+2 else 1+6*t
def right (t : ℤ) (p : ℕ) := if p = 3 then -28*t else 1-6*t

/-- With the two fixed odd primes the required height is at most linear.
    The construction uses both orientations at each prime. -/
theorem sharp_identity (t : ℤ) :
    15 * total (15*t) {3,5} (left t) (right t) = 15*t*(15*t+1) := by
  have h (p : ℕ) (hp : p.Prime) (x : ℤ) : (p:ℤ)*wr p 1 x = x-x^p := by
    have hh := clear_F hp x
    unfold F at hh
    linarith
  have ha := h 3 Nat.prime_three (15*t)
  have hb := h 3 Nat.prime_three (15*t+1)
  have hc := h 5 (by decide) (15*t)
  have hd := h 5 (by decide) (15*t+1)
  norm_num only [Nat.cast_ofNat] at ha hb hc hd
  norm_num [total, pair, left, right, row]
  linear_combination 5*(19*t+2)*ha + 5*(-28*t)*hb + 3*(1+6*t)*hc + 3*(1-6*t)*hd

theorem sharp_upper {t : ℤ} (ht : 1 ≤ t) :
    Active {3,5} (left t) (right t) (28*t) ∧
    total (15*t) {3,5} (left t) (right t) ≠ 0 ∧
    6*|total (15*t) {3,5} (left t) (right t)| < 15*t*(15*t+1) := by
  have hid := sharp_identity t
  have hpos : 0 < total (15*t) {3,5} (left t) (right t) := by nlinarith
  refine ⟨?_,hpos.ne',?_⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · refine ⟨Nat.prime_three,?_⟩
      simp [left,right,abs_le]
      omega
    · refine ⟨by decide,?_⟩
      simp [left,right,abs_le]
      omega
  · rw [abs_of_pos hpos,← hid]
    omega

/-- Every representation below the same threshold on this support
    has height strictly greater than b/80. -/
theorem sharp_lower {b H : ℤ} {u v : ℕ → ℤ} (hb : 1 ≤ b)
    (hH : 1 ≤ H) (hs : Active {3,5} u v H)
    (hn : total b {3,5} u v ≠ 0)
    (hw : 6*|total b {3,5} u v| < b*(b+1)) : b < 80*H := by
  obtain ⟨p,hp,h5,h⟩ := height_or_index hs hH hb hn hw
  simp only [mem_insert,mem_singleton] at hp
  have he : p = 5 := by omega
  rw [he] at h
  omega
#print axioms sharp_identity
#print axioms sharp_upper
#print axioms sharp_lower
end Tier0.FermatRows.Height
