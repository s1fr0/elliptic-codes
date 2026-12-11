module

public import EllipticCodes.ChartMatrix
public import EllipticCodes.Contact

/-! A full-rank jet matrix at the generic center in the pole-order basis
of L(kO), selected using any smooth rational point. -/

@[expose] public section

namespace EllipticCodes

open Matrix
open scoped Matrix

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

abbrev MessageIndex (k : ℕ) := Fin ((k/2+1) + ((k-1)/2))
noncomputable def poleBasis (k : ℕ) (i : MessageIndex k) : W.CoordinateRing :=
  messageFunction W k (Polynomial.degreeLT.basisProd F (k/2+1) ((k-1)/2) i)

noncomputable def genericJetMatrix (k : ℕ) : Matrix (Fin (k+1)) (MessageIndex k) W.CoordinateRing :=
  fun j i => (invariantDerivation W)^[j.val] (poleBasis W k i)

theorem derivatives_of_basis_sum {k : ℕ} (c : MessageIndex k → F) (j : ℕ) :
    (invariantDerivation W)^[j] (∑ i, c i • poleBasis W k i) =
      ∑ i, c i • (invariantDerivation W)^[j] (poleBasis W k i) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun i _ => (invariantDerivation W).toLinearMap.map_smul _ _

theorem basis_coordinates {k : ℕ} {f : W.CoordinateRing} (hf : PoleBound W k f) :
    ∃ c : MessageIndex k → F, f = ∑ i, c i • poleBasis W k i := by
  obtain ⟨v,rfl⟩ := (messageFunction_range W k f).mpr hf
  let b := Polynomial.degreeLT.basisProd F (k/2+1) ((k-1)/2)
  refine ⟨b.repr v, ?_⟩
  have eq := congrArg (messageFunction W k) (b.sum_repr v)
  simpa only [map_sum, map_smul, poleBasis, b] using eq.symm

/-- A single constant rectangular matrix produces a nonzero determinant
over the coordinate ring; the same matrix works for every received word. -/
theorem generic_jet_minor {p k : ℕ} [CharP F p] (pos : 0 < k) (hk : k < p)
    (P : {xy : F × F // W.Equation xy.1 xy.2}) (smooth : W.Nonsingular P.val.1 P.val.2) :
    ∃ B : Matrix (MessageIndex k) (Fin (k+1)) F,
      ((B.map (algebraMap F W.CoordinateRing)) * genericJetMatrix W k).det ≠ 0 := by
  classical
  let e := pointEval W P
  let b := Polynomial.degreeLT.basisProd F (k/2+1) ((k-1)/2)
  let M := (genericJetMatrix W k).map e
  have inj : Function.Injective M.mulVec := by
    apply (injective_iff_map_eq_zero M.mulVecLin).mpr
    intro c zero
    let v := ∑ i, c i • b i
    have funEq : messageFunction W k v = ∑ i, c i • poleBasis W k i := by simp [v,b,poleBasis]
    have jet : messageJet W k hk P v = 0 := by
      apply (localJet_eq_zero_iff _ _ hk _).mpr
      intro j hj
      rw [funEq, derivatives_of_basis_sum, map_sum]
      have coord := congrFun zero ⟨j,hj⟩
      simpa [M, Matrix.mulVec, dotProduct, genericJetMatrix, mul_comm, e] using coord
    have vec := messageJet_injective W hk pos P smooth (jet.trans (map_zero _).symm)
    funext i
    have atI := congrArg (fun v => b.repr v i) vec
    simpa [v, Finsupp.single_apply] using atI
  obtain ⟨B,_,hB⟩ := invertible_jet_combination e (genericJetMatrix W k) inj
  exact ⟨B,hB⟩

end EllipticCodes
