import PrimeSpacing
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option warningAsError true
namespace Tier0.Pasten
open Finset

variable {b m Z p : ℕ}

/-- A single Bézout coefficient supplies all local residues simultaneously. -/
theorem bounded_residues (hb : 0 < b) (T : ℕ) :
    ∃ (g : ℕ) (y : ℕ → ℤ) (k : ℤ), den 1 b * g = b ∧
      (∀ p ∈ b.primeFactors, (y p).natAbs ≤ p) ∧
      deriv y b + b*k = (T:ℤ)*g := by
  let x := deriv 1 b
  let g := Int.gcd b x
  have hg : den 1 b * g = b := by
    unfold g
    rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast]
    apply gcd_from_clearing hb
    intro k
    have h := den_iff (ψ:=1) (t:=(k:ℤ)) (n:=b)
    rwa [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast,Int.natCast_dvd_natCast] at h
  let L := (T:ℤ)*Int.gcdB b x
  let y := fun p : ℕ => L % (p:ℤ)
  have hy (p : ℕ) (hp : p ∈ b.primeFactors) : (y p).natAbs ≤ p := by
    have hpos : (0:ℤ) < p := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
    have := Int.emod_lt_of_pos L hpos
    have := Int.emod_nonneg L hpos.ne'
    unfold y
    omega
  have hd : (b:ℤ) ∣ deriv y b - L*x := by
    unfold x deriv
    rw [mul_sum,← sum_sub_distrib]
    apply dvd_sum
    intro p hp
    rw [mul_left_comm L,← mul_sub]
    apply (single_term hp _).mpr
    simp only [coeff, Pi.one_apply, mul_one,mul_comm L,← mul_sub]
    exact dvd_mul_of_dvd_right (Int.dvd_sub_self_of_emod_eq (show L % (p:ℤ) = y p from rfl)) _
  obtain ⟨u,hu⟩ := hd
  refine ⟨g,y,(T:ℤ)*Int.gcdA b x-u,hg,hy,?_⟩
  have he : (g:ℤ) = (b:ℤ)*Int.gcdA b x + x*Int.gcdB b x := Int.gcd_eq_gcd_ab _ _
  rw [he]
  unfold L at hu
  linear_combination hu

theorem small_exponent (hs : 1+b = 2^m) (hp : p ∈ b.primeFactors) :
    0 < b.factorization p ∧ b.factorization p < m := by
  obtain ⟨hpr,hd,hb⟩ := Nat.mem_primeFactors.mp hp
  constructor
  · exact (hpr.pow_dvd_iff_le_factorization hb).mp (by simpa using hd)
  · by_contra! hn
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) ((hpr.pow_dvd_iff_le_factorization hb).mpr hn)
    have := Nat.pow_le_pow_left hpr.two_le m
    omega

theorem residue_size (hb : 0 < b) (hs : 1+b = 2^m) {y : ℕ → ℤ}
    (hy : ∀ p ∈ b.primeFactors, (y p).natAbs ≤ p) :
    (deriv y b).natAbs ≤ b*m^2 := by
  have hc : b.primeFactors.card < m := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < (2:ℕ) by decide)).mp
    calc
      2^b.primeFactors.card = ∏ _p ∈ b.primeFactors, (2:ℕ) := by simp
      _ ≤ ∏ p ∈ b.primeFactors, p := prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ b := Nat.le_of_dvd hb (Nat.prod_primeFactors_dvd _)
      _ < 2^m := by omega
  unfold deriv
  apply (Int.natAbs_sum_le _ _).trans
  apply le_trans (b:=∑ _p ∈ b.primeFactors, b*m)
  · apply sum_le_sum
    intro p hp
    simp only [coeff,Int.natAbs_mul,Int.natAbs_natCast]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (small_exponent hs hp).2.le (hy p hp))).trans
    rw [mul_comm m,← mul_assoc,Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)]
  · rw [sum_const,smul_eq_mul,pow_two,← mul_assoc b,mul_comm (b*m) m]
    exact Nat.mul_le_mul_right _ hc.le

/-- Saving a factor Z, up to the explicit polynomial in m. -/
def HasSaving (b m Z : ℕ) : Prop :=
  ∃ ψ : ℕ → ℤ, AdditiveAt ψ 1 b (2^m) ∧ wr ψ 1 b ≠ 0 ∧
    ∀ p, (ψ p).natAbs * Z ≤ 3*m^2*b

theorem carry_bound {g : ℕ} {y : ℕ → ℤ} {k : ℤ}
    (hb : 0 < b) (hs : 1+b = 2^m)
    (hy : ∀ p ∈ b.primeFactors, (y p).natAbs ≤ p)
    (he : deriv y b + b*k = ((2^m/2:ℕ):ℤ)*m*g) :
    k.natAbs ≤ m*g + m^2 := by
  have h : (b:ℤ)*k = ((2^m/2:ℕ):ℤ)*m*g - deriv y b := by omega
  have hu := Int.natAbs_sub_le (((2^m/2:ℕ):ℤ)*m*g) (deriv y b)
  rw [← h] at hu
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hu
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [mul_add,← mul_assoc]
  exact hu.trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) (residue_size hb hs hy))

/-- Increase the coefficient at p by pk after scaling all residues by v_p(b).
This clears the carry without division by v_p(b). -/
theorem lift_at (hm : 0 < m) (hs : 1+b = 2^m) (hp : p ∈ b.primeFactors)
    (hpZ : p*Z ≤ den 1 b) (hall : ∀ q ∈ b.primeFactors, q*Z ≤ b) :
    HasSaving b m Z := by
  have hb := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2
  have h2 : 2 ∣ 2^m := (dvd_refl _).pow hm.ne'
  have hnot (q) (hq : q ∈ b.primeFactors) : q ≠ 2 := by
    rintro rfl
    have := Nat.dvd_of_mem_primeFactors hq
    omega
  obtain ⟨g,y,k,hg,hy,he⟩ := bounded_residues hb (2^m/2*m)
  rw [Nat.cast_mul] at he
  have hk := carry_bound hb hs hy he
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos (by rw [← hg]; exact dvd_mul_left _ _) hb
  let e := b.factorization p
  have hval : 0 < e ∧ e < m := small_exponent hs hp
  let ψ : ℕ → ℤ := fun q =>
    if q = 2 then (e:ℤ)*g
    else if q ∈ b.primeFactors then (e:ℤ)*y q + (if q = p then (p:ℤ)*k else 0)
    else 0
  have hψ2 : ψ 2 = (e:ℤ)*g := if_pos rfl
  have hψ (q) (hq : q ∈ b.primeFactors) :
      ψ q = (e:ℤ)*y q + (if q = p then (p:ℤ)*k else 0) := by simp only [ψ,if_neg (hnot q hq),if_pos hq]
  have ha : AdditiveAt ψ 1 b (2^m) := by
    have hd : deriv ψ b = (e:ℤ)*deriv y b + ∑ q ∈ b.primeFactors,
        if q = p then (e:ℤ)*b*k else 0 := by
      unfold deriv
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro q hq
      rw [coeff,coeff,hψ q hq]
      by_cases h : q = p
      · subst q
        rw [if_pos rfl,if_pos rfl]
        have hdiv : ((b/p:ℕ):ℤ)*p = b := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
        unfold e
        linear_combination (b.factorization p * (k:ℤ)) * hdiv
      · rw [if_neg h,if_neg h]
        ring
    rw [AdditiveAt,deriv_one,zero_add,power_eval Nat.prime_two hm,hψ2,hd,sum_ite_eq',if_pos hp]
    linear_combination (e:ℤ) * he
  refine ⟨ψ,ha,?_,?_⟩
  · have ht : 0 < 2^m/2 := Nat.div_pos (Nat.le_of_dvd (by positivity) h2) (by decide)
    rw [wr_one,coordinate_eval Nat.prime_two hm ha,hψ2]
    have := hval.1
    positivity
  have hv : e ≤ m^2 := hval.2.le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hm2 : m ≤ m^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have hgz : p*Z*g ≤ b := (Nat.mul_le_mul_right _ hpZ).trans hg.le
  have hgz' : g*Z ≤ b := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.pos_of_mem_primeFactors hp))).trans hgz
  intro q
  by_cases hq2 : q = 2
  · rw [hq2,hψ2,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,mul_assoc]
    exact (Nat.mul_le_mul hv hgz').trans (by rw [mul_assoc]; omega)
  by_cases hq : q ∈ b.primeFactors
  · rw [hψ q hq]
    apply (Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)).trans
    rw [add_mul,Int.natAbs_mul,Int.natAbs_natCast,mul_assoc]
    have hfirst := Nat.mul_le_mul hv ((Nat.mul_le_mul_right Z (hy q hq)).trans (hall q hq))
    have hlast : (if q = p then (p:ℤ)*k else 0).natAbs*Z ≤ m^2*b + m^2*b := by
      split
      · rw [Int.natAbs_mul,Int.natAbs_natCast,mul_right_comm, mul_comm (p*Z)]
        apply (Nat.mul_le_mul_right _ hk).trans
        rw [add_mul,mul_assoc,mul_comm g]
        exact Nat.add_le_add (Nat.mul_le_mul hm2 hgz) (Nat.mul_le_mul_left _ (hall p hp))
      · simp
    rw [mul_assoc 3]
    omega
  · simp only [ψ,if_neg hq2,if_neg hq,Int.natAbs_zero,zero_mul,Nat.zero_le]

#print axioms bounded_residues
#print axioms small_exponent
#print axioms residue_size
#print axioms carry_bound
#print axioms lift_at
end Tier0.Pasten
