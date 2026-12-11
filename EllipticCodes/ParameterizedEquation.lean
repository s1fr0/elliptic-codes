module

public import EllipticCodes.EllipticInterpolation
public import EllipticCodes.LineInterpolation

/-! The interpolation equation on an affine received line as a single
multivariate polynomial. The extra variable is the challenge. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial Finset
open scoped Polynomial

variable {F R σ E I : Type*} [Field F] [CommRing R] [Algebra F R] [Fintype E] [Fintype I]

noncomputable def sliceAt (z : R) : MvPolynomial (Option σ) R →ₐ[R] MvPolynomial σ R :=
  aeval (Option.elim' (C z) X)

noncomputable def challengePolynomial (c : Polynomial F) : MvPolynomial (Option σ) R :=
  c.eval₂ (C.comp (algebraMap F R)) (X none)

private theorem challenge_slice (z : F) (c : Polynomial F) :
    sliceAt (σ := σ) (algebraMap F R z) (challengePolynomial c) = C (algebraMap F R (c.eval z)) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq => simpa only [challengePolynomial,Polynomial.eval₂_add,map_add,Polynomial.eval_add] using congrArg₂ (·+·) hp hq
  | monomial n c => simp [challengePolynomial,Polynomial.eval₂_monomial,Polynomial.eval_monomial,sliceAt]

private theorem challenge_degree [Nontrivial R] (c : Polynomial F) :
    (challengePolynomial (σ := σ) (R := R) c).totalDegree ≤ c.natDegree := by
  conv_lhs => rw [c.as_sum_range]
  unfold challengePolynomial
  rw [Polynomial.eval₂_finsetSum]
  apply totalDegree_finsetSum_le
  intro i hi
  rw [Polynomial.eval₂_monomial]
  apply (totalDegree_mul ..).trans
  simp only [RingHom.comp_apply,totalDegree_C,zero_add]
  rw [totalDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

noncomputable def lineEquation [Fintype σ] (W : WeierstrassCurve.Affine F) {H : ℕ}
    (ex : E → σ → ℕ) (c : E × PoleIndex H → Polynomial F) : MvPolynomial (Option σ) W.CoordinateRing :=
  let basis := Polynomial.degreeLT.basisProd F (H/2+1) ((H-1)/2)
  ∑ j, (∑ t, challengePolynomial (c (j,t)) * C (messageFunction W H (basis t))) *
    rename some (monomial (Finsupp.equivFunOnFinite.symm (ex j)) 1)

theorem lineEquation_slice [Fintype σ] (W : WeierstrassCurve.Affine F) {H : ℕ}
    (ex : E → σ → ℕ) (c : E × PoleIndex H → Polynomial F) (z : F) :
    sliceAt (algebraMap F W.CoordinateRing z) (lineEquation W ex c) =
      assembled W ex (fun j => (c j).eval z) := by
  classical
  have restrict (P : MvPolynomial σ W.CoordinateRing) :
      sliceAt (algebraMap F W.CoordinateRing z) (rename some P) = P := by
    induction P using MvPolynomial.induction_on <;> simp_all [sliceAt]
  simp only [lineEquation,assembled,map_sum,map_mul,challenge_slice,restrict,map_smul]
  apply sum_congr rfl
  intro j _
  simp only [sliceAt,aeval_C,Algebra.smul_def,MvPolynomial.algebraMap_eq,Finset.sum_mul]
  apply sum_congr rfl
  intro t _
  rw [← map_mul C,C_mul_monomial,mul_one]

theorem lineEquation_degree [Fintype σ] (W : WeierstrassCurve.Affine F) {H B : ℕ}
    (ex : E → σ → ℕ) (total : ∀ j, ∑ i, ex j i ≤ B)
    (c : E × PoleIndex H → Polynomial F) (degree : ∀ j, (c j).natDegree ≤ B) :
    (lineEquation W ex c).totalDegree ≤ 2*B := by
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul ..).trans
  apply (Nat.add_le_add _ _).trans (show B+B = 2*B by omega).le
  · apply totalDegree_finsetSum_le
    intro t _
    exact (totalDegree_mul ..).trans (by simpa using
      (challenge_degree (σ := σ) (R := W.CoordinateRing) (c (j,t))).trans (degree _))
  · apply (totalDegree_rename_le ..).trans
    apply (totalDegree_monomial_le ..).trans
    simpa [Finsupp.sum_fintype] using total j

theorem elliptic_line_equation (a b : F) {h W H k A B p : ℕ} [CharP F p]
    (P : I → {xy : F × F // (shortModel a b).Equation xy.1 xy.2}) (distinct : Function.Injective P)
    (smooth : ∀ i, (shortModel a b).Nonsingular (P i).val.1 (P i).val.2)
    (u v : I → F) (ex : E → Fin ((h+1)+1) → ℕ) (inj : Function.Injective ex)
    (first : ∀ j, ex j (0 : Fin (h+1)).succ ≤ (h+1)^3)
    (higher : ∀ j, Lattice.weight (fun i : Fin h => ex j i.succ.succ) ≤ W)
    (total : ∀ j, ∑ t, ex j t ≤ B)
    (prec : (h+1)^3 ≤ p) (order : h+1 < (h+1)^3)
    (surplus : 2*Fintype.card I * (2*(h+1)^8*Fintype.card (Lattice.Weighted h (W+(h+1)^3))) <
      Fintype.card E * max 1 H) (budget : H+(k+(h+1))*B < (h+1)^3*A) :
    ∃ Q : MvPolynomial (Option (Fin ((h+1)+1))) (shortModel a b).CoordinateRing,
      Q.totalDegree ≤ 2*B ∧ ∀ z : F, let T := sliceAt (algebraMap F (shortModel a b).CoordinateRing z) Q
      T ≠ 0 ∧ T.totalDegree ≤ B ∧ ∀ f, PoleBound (shortModel a b) k f →
        A ≤ (agree (fun i => pointEval (shortModel a b) (P i) f) (line u v z)).card →
        eval (fun j : Fin ((h+1)+1) => (invariantDerivation (shortModel a b))^[j.val] f) T = 0 := by
  classical
  let C := shortModel a b
  let basis := Polynomial.degreeLT.basisProd F (H/2+1) ((H-1)/2)
  let phi (j : E × PoleIndex H) := messageFunction C H (basis j.2)
  have dim : Fintype.card (E × PoleIndex H) = Fintype.card E * max 1 H := by
    rw [Fintype.card_prod, Fintype.card_fin]; congr 1; omega
  obtain ⟨c,t,degs,prim,matching⟩ := line_interpolation_kernel (invariantDerivation C)
    (fun i => pointEval C (P i)) u v phi (fun j => ex j.1)
    (fun j => (single_le_sum (f := ex j.1) (fun _ _ => Nat.zero_le _) (mem_univ 0)).trans (total _))
    (fun j => first j.1) (fun j => higher j.1) prec order (dim ▸ surplus)
  refine ⟨lineEquation C ex c,lineEquation_degree C ex total c degs,?_⟩
  intro z
  dsimp only
  rw [lineEquation_slice]
  apply equation_from_kernel a b P distinct smooth (line u v z) ex inj total prec order budget
  · obtain ⟨j,hj⟩ := primitive_specializes c t prim z
    exact fun zero => hj (congrFun zero j)
  · exact matching z

end EllipticCodes
