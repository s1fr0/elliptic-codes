module

public import EllipticCodes.ParameterizedEquation
public import EllipticCodes.ParameterChart
public import EllipticCodes.StageFamily

/-! Compatibility of the finite stage family with challenge specialization,
including challenges at which the highest jet of a stage disappears. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial Finset
variable {F R σ τ : Type*} [Field F] [CommRing R] [Algebra F R]

theorem slice_partial (z : R) (i : σ) (P : MvPolynomial (Option σ) R) :
    sliceAt z (pderiv (some i) P) = pderiv i (sliceAt z P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [sliceAt]
  | add a b ha hb => simp [map_add,ha,hb]
  | mul_X a j ha =>
    rw [Derivation.leibniz, map_add, map_mul, Derivation.leibniz]
    cases j with
    | none => simp [sliceAt, smul_eq_mul] at ha ⊢; rw [ha]
    | some j =>
      by_cases h : i = j
      · subst j
        simp [sliceAt,smul_eq_mul] at ha ⊢; rw [ha]
      · simp [sliceAt,smul_eq_mul,h] at ha ⊢; rw [ha]

theorem slice_rename (z : R) (inc : σ → τ) (P : MvPolynomial (Option σ) R) :
    sliceAt z (rename (Option.map inc) P) = rename inc (sliceAt z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [sliceAt]
  | add a b ha hb => simp [ha,hb]
  | mul_X a i ha => cases i <;> simp [sliceAt] at ha ⊢ <;> rw [ha]

theorem eval_paramWord (D : Derivation F R R) (z : F) (f : R) (r : ℕ)
    (P : MvPolynomial (Option (Fin (r+1))) R) :
    eval (paramWord D z f r) P = eval (derivativeWord D f r) (sliceAt (algebraMap F R z) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [sliceAt]
  | add a b ha hb => simp [ha,hb]
  | mul_X a i ha => cases i <;> simp [paramWord,sliceAt] at ha ⊢ <;> rw [ha]

theorem stageFamily_slice [Fintype σ] (z : R) (Q : MvPolynomial (Option σ) R)
    (b : ℕ) {T} (hit : T ∈ stageFamily (sliceAt z Q) b) :
    ∃ U ∈ stageFamily Q b, sliceAt z U = T := by
  classical
  induction b generalizing T with
  | zero =>
    exact ⟨Q,by simp [stageFamily], (show T = sliceAt z Q by simpa [stageFamily] using hit).symm⟩
  | succ b ih =>
    obtain ⟨T,mem,hT⟩ := mem_biUnion.mp hit
    obtain ⟨i,_,rfl⟩ := mem_image.mp hT
    obtain ⟨U,hU,eq⟩ := ih mem
    cases i with
    | none => exact ⟨U,family_step Q hU none,eq⟩
    | some i => exact ⟨_,family_step Q hU (some (some i)),(slice_partial z i U).trans (congrArg _ eq)⟩

noncomputable def paramShort {d : ℕ} (r : Fin (d+1)) (U : MvPolynomial (Option (Fin (d+1))) R) :=
  rename (Option.map (jetClamp r)) U

theorem parameter_regular_family [IsDomain R] {d p b : ℕ} [CharP R p]
    (D : Derivation F R R) (z : F) (f : R) (Q : MvPolynomial (Option (Fin (d+1))) R)
    (nz : sliceAt (algebraMap F R z) Q ≠ 0) (degree : (sliceAt (algebraMap F R z) Q).totalDegree ≤ b)
    (small : b < p) (root : eval (derivativeWord D f d) (sliceAt (algebraMap F R z) Q) = 0) :
    ∃ U ∈ stageFamily Q b, ∃ r : Fin (d+1),
      eval (paramWord D z f r.val) (paramShort r U) = 0 ∧
      eval (paramWord D z f r.val) (pderiv (some (Fin.last r.val)) (paramShort r U)) ≠ 0 := by
  obtain ⟨T,mem,r,_,zero,highest,sep⟩ := regular_family _ (derivativeWord D f d) nz root degree small
  obtain ⟨U,hU,eq⟩ := stageFamily_slice _ Q b mem
  obtain ⟨zt,reg⟩ := shortStage_regular D f r T highest zero sep
  refine ⟨U,hU,r,?_,?_⟩
  · simpa only [eval_paramWord,paramShort,slice_rename,eq,shortStage] using zt
  · simpa only [eval_paramWord,slice_partial,paramShort,slice_rename,eq,shortStage] using reg

end EllipticCodes
