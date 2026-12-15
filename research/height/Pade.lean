import Separation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

namespace Tier0.FermatRows.Height.Pade

/-- Consecutive diagonal approximants at x = 2b+1. The signs 1 and -1
    give denominators and numerators respectively. -/
def poly (x e p : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => x-e*p
  | m+2 => (2*(m:ℤ)+3)*x*poly x e p (m+1) +
    (p^2-((m:ℤ)+1)^2)*poly x e p m

theorem shift (x e p : ℤ) (m : ℕ) (he : e^2 = 1) :
    (x+e)*poly x e (p+1) (m+1) =
      x*poly x e p (m+1) - (p+(m:ℤ)+1)*poly x e p m := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simp only [poly,Nat.cast_zero]
    linear_combination -(p+1)*he
  | one =>
    simp only [poly,Nat.cast_zero,Nat.cast_one]
    linear_combination -3*x*(p+1)*he
  | more m h₀ h₁ =>
    rw [poly.eq_3 x e (p+1) (m+1), poly.eq_3 x e p (m+1)]
    push_cast at h₁ ⊢
    have eq := poly.eq_3 x e p m
    linear_combination (2*m+5)*x*h₁ + ((p+1)^2-(m+2)^2)*h₀ + (p+m+3)*eq

def q (b : ℤ) (p a : ℕ) := poly (2*b+1) 1 p a
def r (b : ℤ) (p a : ℕ) := poly (2*b+1) (-1) p a

def err (b : ℤ) (p a : ℕ) := b^p*r b p a - (b+1)^p*q b p a

theorem step (b : ℤ) (p a : ℕ) :
    2*err b (p+1) (a+1) =
      (2*b+1)*err b p (a+1) - ((p:ℤ)+a+1)*err b p a := by
  unfold err r q
  rw [pow_succ b, pow_succ (b+1)]
  push_cast
  linear_combination b^p*shift (2*b+1) (-1) p a (by decide) -
    (b+1)^p*shift (2*b+1) 1 p a (by decide)

theorem init (b : ℤ) (m : ℕ) : err b 0 m = 0 := by
  induction m using Nat.twoStepInduction with
  | zero => simp [err,q,r,poly]
  | one => simp [err,q,r,poly]
  | more m h₀ h₁ =>
    simp only [err, q, r, Nat.cast_zero, pow_zero, one_mul, sub_eq_zero] at *
    rw [poly.eq_3,poly.eq_3 (2*b+1) 1 0 m,h₀,h₁]

theorem independent (b : ℤ) (p m : ℕ) (hm : m < p) :
    q b p m*r b p (m+1) - r b p m*q b p (m+1) ≠ 0 := by
  induction m with
  | zero =>
    simp only [q,r,poly]
    have hp : 0 < (p:ℤ) := by omega
    linarith
  | succ m ih =>
    have h := ih (by omega)
    have hp : ((m:ℤ)+1)^2 < (p:ℤ)^2 := by
      have hl : (m:ℤ)+1 < p := by omega
      nlinarith
    have e : q b p (m+1)*r b p (m+2) - r b p (m+1)*q b p (m+2) =
        (((m:ℤ)+1)^2-(p:ℤ)^2)*(q b p m*r b p (m+1)-r b p m*q b p (m+1)) := by
      unfold q r
      rw [poly.eq_3 (2*b+1) (-1) p m,poly.eq_3 (2*b+1) 1 p m]
      ring
    rw [e]
    exact mul_ne_zero (sub_ne_zero.mpr hp.ne) h

#print axioms shift
#print axioms step
#print axioms init
#print axioms independent
end Tier0.FermatRows.Height.Pade
