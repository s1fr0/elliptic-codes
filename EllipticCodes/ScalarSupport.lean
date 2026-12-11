module

public import EllipticCodes.ResidualPolynomial
public import EllipticCodes.StageFamily
public import EllipticCodes.Recovery
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.CharP.Algebra

/-! Exact-support counting for all solutions of one elliptic differential
equation. The coefficient field of the zero-pattern lemma is the fraction
field of the affine coordinate ring. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial Matrix Finset
open scoped Matrix

variable {F R I N : Type*} [Field F] [CommRing R] [IsDomain R] [Algebra F R]
  [Fintype I] [Fintype N] [DecidableEq N]

private noncomputable def liftedResidual (D : Derivation F R R) {d k : ℕ}
    (T : MvPolynomial (Fin (d+1)) R) (r : Fin (d+1))
    (J : Matrix (Fin (k+1)) N R) (B : Matrix N (Fin (k+1)) R) (E : Matrix I N R)
    (w : I → R) (i : I) : MvPolynomial (Fin (d+1)) (FractionRing R) :=
  map (algebraMap R (FractionRing R)) (rename (jetInclude r) (chartResidual D (shortStage r T) J B E w i))

theorem scalar_supports_of_equation {p b d k : ℕ} [CharP R p]
    (D : Derivation F R R) (Q : MvPolynomial (Fin (d+1)) R) (nz : Q ≠ 0)
    (below : Q.totalDegree ≤ b) (small : b < p) (J : Matrix (Fin (k+1)) N R)
    (B : Matrix N (Fin (k+1)) R) (minor : (B*J).det ≠ 0) (E : Matrix I N R) (w : I → R) :
    ∃ sets : Finset (Finset I),
      sets.card ≤ ((d+2)^b*(d+1))*((Fintype.card I*(1+2*k*b)+(d+1)).choose (Fintype.card I*(1+2*k*b))) ∧
      ∀ f c, eval (derivativeWord D f d) Q = 0 →
        (∀ j : Fin (k+1), D^[j.val] f = (J *ᵥ c) j) → agree (E *ᵥ c) w ∈ sets := by
  classical
  let idx := (stageFamily Q b) × Fin (d+1)
  let G (a : idx) := liftedResidual D a.1.val a.2 J B E w
  let ι := algebraMap R (FractionRing R)
  have hi := IsFractionRing.injective R (FractionRing R)
  have deg (a : idx) (i : I) : (G a i).totalDegree ≤ 1+2*k*b := by
    let P := chartResidual D (shortStage a.2 a.1.val) J B E w i
    have h := (totalDegree_rename_le (jetClamp a.2) a.1.val).trans
      ((stageFamily_degree Q b a.1.property).trans below)
    have hP := chartResidual_degree D _ h J B E w i
    change (map ι (rename (jetInclude a.2) P)).totalDegree ≤ _
    rw [totalDegree_eq, support_map_of_injective _ hi, ← totalDegree_eq]
    exact (totalDegree_rename_le _ _).trans hP
  refine ⟨allSupports G,(card_allSupports _ _ deg).trans ?_,?_⟩
  · simp only [idx,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simpa using stageFamily_card Q b))
  · intro f c root jets
    obtain ⟨T,mem,r,_,zt,highest,sep⟩ := regular_family Q (derivativeWord D f d) nz root below small
    obtain ⟨zs,reg⟩ := shortStage_regular D f r T highest zt sep
    apply mem_allSupports
    refine ⟨(⟨T,mem⟩,r),ι ∘ derivativeWord D f d,?_⟩
    intro i
    change eval (ι ∘ derivativeWord D f d) (map ι (rename (jetInclude r) _)) = 0 ↔ _
    rw [← MvPolynomial.map_eval, MvPolynomial.eval_rename, map_eq_zero_iff _ hi, mem_agree]
    exact chartResidual_exact D _ J B E w f c i zs reg minor jets

variable (C : WeierstrassCurve.Affine F)

theorem elliptic_list_of_equation {p b d k A : ℕ} [CharP F p] [Nonempty I]
    (P : I → {xy : F × F // C.Equation xy.1 xy.2}) (distinct : Function.Injective P)
    (smooth : ∀ i, C.Nonsingular (P i).val.1 (P i).val.2)
    (hk : 0 < k) (char : k < p) (gap : k < A) (w : I → F)
    (Q : MvPolynomial (Fin (d+1)) C.CoordinateRing) (nz : Q ≠ 0)
    (degree : Q.totalDegree ≤ b) (small : b < p)
    (contains : ∀ f, PoleBound C k f → A ≤ (agree (fun i => pointEval C (P i) f) w).card →
      eval (derivativeWord (invariantDerivation C) f d) Q = 0) :
    ∃ l : Finset C.CoordinateRing,
      l.card ≤ ((d+2)^b*(d+1))*((Fintype.card I*(1+2*k*b)+(d+1)).choose (Fintype.card I*(1+2*k*b))) ∧
      ∀ f, f ∈ l ↔ PoleBound C k f ∧ A ≤ (agree (fun i => pointEval C (P i) f) w).card := by
  classical
  let e := fun i => pointEval C (P i)
  let ι := algebraMap F C.CoordinateRing
  let : CharP C.CoordinateRing p := charP_of_injective_algebraMap ι.injective p
  let J := genericJetMatrix C k
  let E : Matrix I (MessageIndex k) C.CoordinateRing := fun i j => ι (e i (poleBasis C k j))
  obtain ⟨B,det⟩ := generic_jet_minor C hk char (P (Classical.arbitrary I)) (smooth _)
  obtain ⟨sets,num,coverage⟩ := scalar_supports_of_equation (invariantDerivation C) Q nz degree small
    J (B.map ι) det E (ι ∘ w)
  obtain ⟨l,_,spec⟩ := elliptic_erasure_list C P distinct w k A gap
  refine ⟨l, (Finset.card_le_card_of_injOn (fun f => agree (fun i => e i f) w) ?_ ?_).trans num, spec⟩
  · intro f hf
    obtain ⟨pole,qual⟩ := (spec f).mp hf
    obtain ⟨c,hc⟩ := basis_coordinates C pole
    let v := ι ∘ c
    have array (j : Fin (k+1)) : (invariantDerivation C)^[j.val] f = (J *ᵥ v) j := by
      rw [hc,derivatives_of_basis_sum]
      simp [J,v,ι,genericJetMatrix,Matrix.mulVec,dotProduct,Algebra.smul_def,mul_comm]
    have total := coverage f v (contains f pole qual) array
    have sameSet : agree (E *ᵥ v) (ι ∘ w) = agree (fun i => e i f) w := by
      ext i
      simp only [mem_agree,Function.comp_apply]
      have evaluation : (E *ᵥ v) i = ι (e i f) := by
        rw [hc]
        simp [E,v,Matrix.mulVec,dotProduct,mul_comm,e,ι]
      rw [evaluation, ι.injective.eq_iff]
    change agree (fun i => e i f) w ∈ sets
    rwa [← sameSet]
  · intro f hf g hg same
    obtain ⟨pf,qf⟩ := (spec f).mp hf
    apply unique_on_positions C P distinct pf ((spec g).mp hg).1 _ (gap.trans_le qf)
    intro i hi
    change agree (fun i => e i f) w = agree (fun i => e i g) w at same
    change i ∈ agree (fun i => e i f) w at hi
    exact (mem_agree.mp hi).trans (mem_agree.mp (same ▸ hi)).symm

end EllipticCodes
