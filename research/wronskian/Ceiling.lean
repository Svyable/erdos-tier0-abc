import ExactSpan
import Tier0.Abc

set_option autoImplicit false
set_option warningAsError true

namespace Tier0.FermatRows

theorem full_cost (t : ℕ) : cost (fun _ => True) t = rad t := by
  simp [cost, support, rad]

/-- An upper bound sought on one nonzero integral combination. -/
def Ceiling (P : ℕ → Prop) (a b c : ℕ) (ε K : ℝ) : Prop :=
  ∃ w ∈ lattice P a b c, w ≠ 0 ∧
    (w.natAbs : ℝ) ≤ K * (a:ℝ) * b * (rad (a*b*c) : ℝ)^ε

theorem necessary {P : ℕ → Prop} {a b c : ℕ} {ε K : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : a+b=c) (h : Ceiling P a b c ε K) :
    (c:ℝ) ≤ K * (cost P (a*b*c):ℝ) * (rad (a*b*c):ℝ)^ε := by
  obtain ⟨w,hw,hn,hu⟩ := h
  have ht : a*b*c ≠ 0 := by have : 0<c := by omega
                            positivity
  have hd := Ideal.mem_span_singleton.mp (span_le ht hc hw)
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hd)
  have hl : (least P (a*b*c) : ℝ) ≤ K * (a:ℝ) * b * (rad (a*b*c) : ℝ)^ε :=
    le_trans (by exact_mod_cast hh) hu
  have he : (cost P (a*b*c):ℝ) * least P (a*b*c) = (a:ℝ)*b*c := by
    exact_mod_cast cost_mul_least P (a*b*c)
  apply le_of_mul_le_mul_left _ (show 0 < (a:ℝ)*b by positivity)
  rw [← he]
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (cost P (a*b*c):ℝ))).trans_eq
    (by ring)

/-- The bound necessary for a short combination is attained by the
least positive generator. No loss in K, even for a prescribed set P. -/
theorem ceiling_iff {P : ℕ → Prop} (hbase : P 2 ∨ P 3) {a b c : ℕ} {ε K : ℝ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (hc : a+b=c) :
    Ceiling P a b c ε K ↔ (c:ℝ) ≤ K * (cost P (a*b*c):ℝ) * (rad (a*b*c):ℝ)^ε := by
  refine ⟨necessary ha hb hc, fun h => ?_⟩
  have ht : 0<c := by omega
  have hmul := cost_mul_least P (a*b*c)
  have hpos : 0 < cost P (a*b*c) * least P (a*b*c) := by rw [hmul]; positivity
  have hp := Nat.pos_of_mul_pos_right hpos
  have hq := Nat.pos_of_mul_pos_left hpos
  refine ⟨_, least_mem hbase hab hc, by exact_mod_cast hq.ne', ?_⟩
  rw [Int.natAbs_natCast]
  apply le_of_mul_le_mul_left _ (show 0 < (cost P (a*b*c):ℝ) by positivity)
  have he : (cost P (a*b*c):ℝ) * least P (a*b*c) = (a:ℝ)*b*c := by exact_mod_cast hmul
  rw [he]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (a:ℝ)*b)).trans_eq (by ring)

theorem fixed_constant {a b c : ℕ} {ε K : ℝ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (hc : a+b=c) :
    Ceiling (fun _ => True) a b c ε K ↔
      (c:ℝ) ≤ K * (rad (a*b*c):ℝ)^(1+ε) := by
  rw [ceiling_iff (Or.inr trivial) ha hb hab hc, full_cost,
    Real.rpow_add (by exact_mod_cast (rad_pos (n:=a*b*c)) : 0 < (rad (a*b*c):ℝ)),
    Real.rpow_one, mul_assoc]

theorem abcAt_iff (ε : ℝ) : AbcAt ε ↔
    ∃ K : ℝ, ∀ a b c : ℕ, 0<a → 0<b → a.Coprime b → a+b=c →
      Ceiling (fun _ => True) a b c ε K := by
  constructor
  · rintro ⟨K,h⟩
    exact ⟨K, fun a b c ha hb hab hc => (fixed_constant ha hb hab hc).mpr (h a b c ha hb hab hc)⟩
  · rintro ⟨K,h⟩
    exact ⟨K, fun a b c ha hb hab hc => (fixed_constant ha hb hab hc).mp (h a b c ha hb hab hc)⟩

#print axioms full_cost
#print axioms necessary
#print axioms ceiling_iff
#print axioms fixed_constant
#print axioms abcAt_iff
end Tier0.FermatRows
