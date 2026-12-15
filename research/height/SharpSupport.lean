import Neighbor
import Realize
import Bands
import Window
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace Tier0.FermatRows.Height.Pade
open Finset

def Smooth (c : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p ∣ (c-1)*c → (8*(p:ℤ))^3 < (↑((c-1):ℕ):ℤ)

theorem support_three {c : ℕ} (hc : 1 < c) (hs : Smooth c)
    {s : Finset ℕ} {u v : ℕ → ℤ} {H : ℤ}
    (ha : Active s u v H) (hd : ∀ p ∈ s, p ∣ (c-1)*c)
    (hh : 3*H ≤ (↑((c-1):ℕ):ℤ))
    (hw : |total (↑((c-1):ℕ):ℤ) s u v| ≤ (↑((c-1):ℕ):ℤ)*((↑((c-1):ℕ):ℤ)+1)) :
    s ⊆ {2,3,5} := by
  intro i hi
  have hi' := (ha i hi).1
  have hi2 := hi'.two_le
  have hil : i < 7 := by
    by_contra! hbad
    let p := s.max' ⟨i,hi⟩
    have hp : p ∈ s := max'_mem s _
    have hp7 : 7 ≤ p := hbad.trans (le_max' s i hi)
    have hpd := Int.natCast_dvd_natCast.mpr (hd p hp)
    rw [Nat.cast_mul,show (c:ℤ) = (↑((c-1):ℕ):ℤ)+1 by omega] at hpd
    exact (not_lt.mpr hw) (exclude_large ha hp hp7 (fun j hj => le_max' s j hj)
      hpd (hs p (ha p hp).1 hp7 (hd p hp)) hh)
  simp only [mem_insert,mem_singleton]
  rcases hi'.eq_two_or_odd with he|he <;> omega

theorem total_three (b : ℤ) (u v : ℕ → ℤ) :
    total b {2,3,5} u v = Three.value b (u 2) (v 2) (u 3) (v 3) (u 5) (v 5) := by
  norm_num [total,Three.value,add_assoc]

theorem box_of_rep {c : ℕ} {H w : ℤ} (hc : 1 < c) (hs : Smooth c)
    (hH : 0 ≤ H) (hh : 3*H ≤ (↑((c-1):ℕ):ℤ))
    (hw : |w| ≤ (↑((c-1):ℕ):ℤ)*((↑((c-1):ℕ):ℤ)+1)) (hr : Rep c H w) :
    ∃ j k x y a d : ℤ, Three.Box H j k x y a d ∧
      Three.value (↑((c-1):ℕ):ℤ) j k x y a d = w := by
  obtain ⟨s,u,v,ha,hd,rfl⟩ := hr
  have hsub := support_three hc hs ha hd hh hw
  let U := fun i => if i ∈ s then u i else 0
  let V := fun i => if i ∈ s then v i else 0
  have hb (i : ℕ) : |U i| ≤ H ∧ |V i| ≤ H := by
    by_cases h : i ∈ s
    · simpa only [U,V,if_pos h] using (ha i h).2.2
    · simp [U,V,h,hH]
  refine ⟨U 2,V 2,U 3,V 3,U 5,V 5,⟨(hb 2).1,(hb 2).2,(hb 3).1,(hb 3).2,hb 5⟩,?_⟩
  rw [← total_three]
  unfold total
  refine Eq.trans (sum_subset hsub ?_).symm (sum_congr rfl ?_)
  · intro i _ hn
    simp [pair,U,V,hn]
  · intro i hi
    simp [U,V,hi]

theorem rep_of_box {c : ℕ} {H j k x y a d : ℤ} (h15 : 15 ∣ c-1)
    (h : Three.Box H j k x y a d) :
    Rep c H (Three.value (↑((c-1):ℕ):ℤ) j k x y a d) := by
  let U := fun i : ℕ => if i=2 then j else if i=3 then x else a
  let V := fun i : ℕ => if i=2 then k else if i=3 then y else d
  let S : Finset ℕ := {2,3,5}
  let s := S.filter (fun i => U i ≠ 0 ∨ V i ≠ 0)
  have hd : 2 ∣ (c-1)*c := by
    rcases Nat.even_or_odd c with ⟨e,he⟩|⟨e,he⟩
    · exact dvd_mul_of_dvd_right ⟨e,by omega⟩ _
    · exact dvd_mul_of_dvd_left ⟨e,by omega⟩ _
  refine ⟨s,U,V,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hm,hn⟩ := mem_filter.mp hi
    simp only [S,mem_insert,mem_singleton] at hm
    obtain ⟨hj,hk,hx,hy,ha,hd'⟩ := h
    refine ⟨?_,hn,?_⟩
    · rcases hm with rfl|rfl|rfl <;> decide
    · rcases hm with rfl|rfl|rfl <;> norm_num [U,V,hj,hk,hx,hy,ha,hd']
  · intro i hi
    have hm := (mem_filter.mp hi).1
    simp only [S,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact hd
    · exact dvd_mul_of_dvd_left (dvd_trans (by decide : 3 ∣ 15) h15) _
    · exact dvd_mul_of_dvd_left (dvd_trans (by decide : 5 ∣ 15) h15) _
  · refine Eq.trans (b:=total (↑((c-1):ℕ):ℤ) S U V) ?_ ?_
    · apply sum_subset (filter_subset _ _)
      intro i hi hn
      have hz : ¬(U i ≠ 0 ∨ V i ≠ 0) := fun hp => hn (mem_filter.mpr ⟨hi,hp⟩)
      push Not at hz
      simp [pair,hz.1,hz.2]
    · unfold S
      rw [total_three]
      norm_num [U,V]

#print axioms support_three
#print axioms total_three
#print axioms box_of_rep
#print axioms rep_of_box
end Tier0.FermatRows.Height.Pade
