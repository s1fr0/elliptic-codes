module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.Ring

/-! Arithmetic in the affine normal form u(x) + y v(x), with y² = F(x). -/

@[expose] public section

namespace EllipticCodes.VectorField

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K]

abbrev Normal (K : Type*) [Field K] := K[X] × K[X]

noncomputable def mul (F : K[X]) (a b : Normal K) : Normal K :=
  (a.1*b.1 + F*a.2*b.2, a.1*b.2 + a.2*b.1)

noncomputable def deriv (F : K[X]) (a : Normal K) : Normal K :=
  (F.derivative*a.2 + 2*F*a.2.derivative, 2*a.1.derivative)

noncomputable def eval (x y : K) (a : Normal K) : K :=
  a.1.eval x + y*a.2.eval x

theorem eval_product (F : K[X]) (x y : K) (onCurve : y^2 = F.eval x) (a b : Normal K) :
    eval x y (mul F a b) = eval x y a * eval x y b := by
  simp only [eval, mul, eval_add, eval_mul, ← onCurve]
  ring

theorem deriv_add (F : K[X]) (a b : Normal K) :
    deriv F (a+b) = deriv F a + deriv F b := by
  ext1 <;> simp [deriv] <;> ring

theorem deriv_product (F : K[X]) (a b : Normal K) :
    deriv F (mul F a b) = mul F (deriv F a) b + mul F a (deriv F b) := by
  ext1 <;> simp [deriv, mul, derivative_mul] <;> ring

theorem deriv_coordinates (F : K[X]) :
    deriv F (X, 0) = (0, 2) ∧ deriv F (0, 1) = (F.derivative, 0) := by
  simp [deriv]

/-- The two coordinate derivatives cannot both vanish at a smooth affine
point, including the points with y = 0. -/
theorem coordinate_derivatives_nonzero (F : K[X]) (x y : K) (h2 : (2 : K) ≠ 0)
    (onCurve : y^2 = F.eval x) (simple : F.eval x = 0 → F.derivative.eval x ≠ 0) :
    eval x y (deriv F (X, 0)) ≠ 0 ∨ eval x y (deriv F (0, 1)) ≠ 0 := by
  rw [(deriv_coordinates F).1, (deriv_coordinates F).2]
  by_cases hy : y = 0
  · right
    simpa [eval, hy] using simple (by simpa [hy] using onCurve.symm)
  · left
    simpa [eval] using mul_ne_zero hy h2

/-- Pole-order bound on u(x) + y v(x); a zero coefficient contributes no pole. -/
def NormalPoleBound (g k : ℕ) (a : Normal K) : Prop :=
  (a.1 = 0 ∨ 2*a.1.natDegree ≤ k) ∧
    (a.2 = 0 ∨ 2*a.2.natDegree + (2*g+1) ≤ k)

theorem deriv_poleBound (F : K[X]) {g k : ℕ} (hg : 1 ≤ g) (hF : F.natDegree = 2*g+1)
    {a : Normal K} (h : NormalPoleBound g k a) : NormalPoleBound g (k+(2*g-1)) (deriv F a) := by
  rcases a with ⟨u, v⟩
  change (u = 0 ∨ 2*u.natDegree ≤ k) ∧ (v = 0 ∨ 2*v.natDegree + (2*g+1) ≤ k) at h
  rcases h with ⟨hu, hv⟩
  have mulTwo (p : K[X]) : ((2 : K[X])*p).natDegree ≤ p.natDegree := by
    simpa using (Polynomial.natDegree_mul_le (p := (2 : K[X])) (q := p))
  constructor
  · by_cases vz : v = 0
    · left; simp [deriv, vz]
    right
    change 2*(F.derivative*v+2*F*v.derivative).natDegree ≤ _
    have dv := hv.resolve_left vz
    have du : (F.derivative*v).natDegree ≤ 2*g + v.natDegree :=
      (Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add_right
        ((Polynomial.natDegree_derivative_le F).trans_eq (by omega)) _)
    have dv' : (2*F*v.derivative).natDegree ≤ 2*g + v.natDegree := by
      by_cases z : v.natDegree = 0
      · simp [Polynomial.derivative_of_natDegree_zero z]
      have hmul := Polynomial.natDegree_mul_le (p := 2*F) (q := v.derivative)
      have hdiff := Polynomial.natDegree_derivative_le v
      have := mulTwo F
      omega
    have sumdeg := (Polynomial.natDegree_add_le ..).trans (max_le du dv')
    omega
  · by_cases z : u.natDegree = 0
    · left; simp [deriv, Polynomial.derivative_of_natDegree_zero z]
    right
    change 2*((2 : K[X])*u.derivative).natDegree + (2*g+1) ≤ _
    have hdu := (mulTwo u.derivative).trans (Polynomial.natDegree_derivative_le u)
    have hu' := hu.resolve_left (fun hu => z (by simp [hu]))
    omega

theorem iterated_poleBound (F : K[X]) {g k : ℕ} (hg : 1 ≤ g) (hF : F.natDegree = 2*g+1)
    {a : Normal K} (h : NormalPoleBound g k a) (j : ℕ) :
    NormalPoleBound g (k+j*(2*g-1)) ((deriv F)^[j] a) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    simpa [Function.iterate_succ_apply', Nat.succ_mul, Nat.add_assoc] using
      deriv_poleBound F hg hF ih

end EllipticCodes.VectorField
