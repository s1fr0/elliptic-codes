module

public import EllipticCodes.ParameterStages
public import EllipticCodes.LineResidual
public import EllipticCodes.ScalarSupport
public import EllipticCodes.BoundedDimension

/-! One bounded family of polynomial agreement patterns contains the
support of every candidate at every challenge on a fixed received line. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial Matrix Finset
open scoped Matrix

variable {F R I N : Type*} [Field F] [CommRing R] [IsDomain R] [Algebra F R]
  [Fintype I] [Fintype N] [DecidableEq N]

theorem line_supports_of_equation {p b d k : ℕ} [CharP R p]
    (D : Derivation F R R) (Q : MvPolynomial (Option (Fin (d+1))) R)
    (total : Q.totalDegree ≤ 2*b)
    (slices : ∀ z : F, let T := sliceAt (algebraMap F R z) Q
      T ≠ 0 ∧ T.totalDegree ≤ b) (small : b < p) (J : Matrix (Fin (k+1)) N R)
    (B : Matrix N (Fin (k+1)) R) (minor : (B*J).det ≠ 0) (E : Matrix I N R) (u v : I → R) :
    ∃ sets : Finset (Finset I),
      sets.card ≤ ((d+3)^b*(d+1))*((Fintype.card I*(1+2*k*(2*b))+(d+2)).choose (Fintype.card I*(1+2*k*(2*b)))) ∧
      ∀ (z : F) f c, eval (derivativeWord D f d) (sliceAt (algebraMap F R z) Q) = 0 →
        (∀ j : Fin (k+1), D^[j.val] f = (J *ᵥ c) j) →
        agree (E *ᵥ c) (fun i => u i+algebraMap F R z*v i) ∈ sets := by
  classical
  let idx := (stageFamily Q b) × Fin (d+1)
  let ι := algebraMap R (FractionRing R)
  let G (a : idx) (i : I) := map ι (rename (Option.map (jetInclude a.2))
    (paramResidual D (paramShort a.2 a.1.val) J B E u v i))
  have hi := IsFractionRing.injective R (FractionRing R)
  have deg (a : idx) (i : I) : (G a i).totalDegree ≤ 1+2*k*(2*b) := by
    have h := (totalDegree_rename_le (Option.map (jetClamp a.2)) a.1.val).trans
      ((stageFamily_degree Q b a.1.property).trans total)
    have hP := paramResidual_degree D _ h J B E u v i
    unfold G
    rw [totalDegree_eq, support_map_of_injective _ hi, ← totalDegree_eq]
    exact (totalDegree_rename_le _ _).trans hP
  refine ⟨allSupports G,(card_allSupports _ _ deg).trans ?_,?_⟩
  · simp only [idx,Fintype.card_prod,Fintype.card_coe,Fintype.card_option,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simpa using stageFamily_card Q b))
  · intro z f c root jets
    obtain ⟨U,mem,r,zero,reg⟩ := parameter_regular_family D z f Q (slices z).1 (slices z).2 small root
    apply mem_allSupports
    refine ⟨(⟨U,mem⟩,r),ι ∘ paramWord D z f d,?_⟩
    intro i
    change eval (ι ∘ paramWord D z f d) (map ι (rename (Option.map (jetInclude r)) _)) = 0 ↔ _
    rw [← MvPolynomial.map_eval, MvPolynomial.eval_rename, map_eq_zero_iff _ hi, mem_agree]
    have hword : (paramWord D z f d) ∘ Option.map (jetInclude r) = paramWord D z f r.val := by
      funext t
      cases t <;> rfl
    rw [hword]
    exact paramResidual_exact D _ J B E u v z f c i zero reg minor jets

variable (C : WeierstrassCurve.Affine F)

theorem elliptic_line_of_equation {p b d k A : ℕ} [Fintype F] [CharP F p] [Nonempty I]
    (P : I → {xy : F × F // C.Equation xy.1 xy.2}) (distinct : Function.Injective P)
    (smooth : ∀ i, C.Nonsingular (P i).val.1 (P i).val.2)
    (hk : 0 < k) (shorter : k < Fintype.card I) (char : k < p) (u v : I → F)
    (Q : MvPolynomial (Option (Fin (d+1))) C.CoordinateRing) (degree : Q.totalDegree ≤ 2*b) (small : b < p)
    (valid : ∀ z, let T := sliceAt (algebraMap F C.CoordinateRing z) Q
      T ≠ 0 ∧ T.totalDegree ≤ b ∧ ∀ f, PoleBound C k f →
        A ≤ (agree (fun i => pointEval C (P i) f) (line u v z)).card →
        eval (derivativeWord (invariantDerivation C) f d) T = 0) :
    ∃ T : Finset F,
      T.card ≤ ((d+3)^b*(d+1))*((Fintype.card I*(1+2*k*(2*b))+(d+2)).choose (Fintype.card I*(1+2*k*(2*b)))) ∧
      ∀ z ∉ T, ∀ f : Message F k, A ≤ (agree (ellipticEncoder C k P f) (line u v z)).card →
        ∃ f₀ f₁ : Message F k, f = f₀ + z • f₁ ∧ ∀ i,
          (ellipticEncoder C k P f i = line u v z i ↔
            ellipticEncoder C k P f₀ i = u i ∧ ellipticEncoder C k P f₁ i = v i) := by
  classical
  let e := fun i => pointEval C (P i)
  let ι := algebraMap F C.CoordinateRing
  let : CharP C.CoordinateRing p := charP_of_injective_algebraMap ι.injective p
  let J := genericJetMatrix C k
  let E : Matrix I (MessageIndex k) C.CoordinateRing := fun i j => ι (e i (poleBasis C k j))
  let code := ellipticEncoder C k P
  obtain ⟨B,det⟩ := generic_jet_minor C hk char (P (Classical.arbitrary I)) (smooth _)
  obtain ⟨sets,num,coverage⟩ := line_supports_of_equation (invariantDerivation C) Q degree
    (fun z => ⟨(valid z).1,(valid z).2.1⟩) small J (B.map ι) det E (ι ∘ u) (ι ∘ v)
  have allHit : ∀ z y, y ∈ LinearMap.range code → A ≤ (agree y (line u v z)).card →
      agree y (line u v z) ∈ sets := by
    rintro z y ⟨x,rfl⟩ many
    let f := messageFunction C k x
    have pole := (messageFunction_range C k f).mp ⟨x,rfl⟩
    obtain ⟨c,hc⟩ := basis_coordinates C pole
    let vec := ι ∘ c
    have array (j : Fin (k+1)) : (invariantDerivation C)^[j.val] f = (J *ᵥ vec) j := by
      rw [hc,derivatives_of_basis_sum]
      simp [J,vec,ι,genericJetMatrix,Matrix.mulVec,dotProduct,Algebra.smul_def,mul_comm]
    have hit := coverage z f vec ((valid z).2.2 f pole many) array
    have eq : agree (E *ᵥ vec) (fun i => (ι ∘ u) i+algebraMap F C.CoordinateRing z*(ι ∘ v) i) =
        agree (code x) (line u v z) := by
      ext i
      simp only [mem_agree,Function.comp_apply]
      have evaluation : (E *ᵥ vec) i = ι (e i f) := by
        rw [hc]
        simp [E,vec,Matrix.mulVec,dotProduct,mul_comm,e,ι]
      change (E *ᵥ vec) i = ι (u i) + ι z * ι (v i) ↔ e i f = u i + z*v i
      rw [evaluation,← map_mul,← map_add,ι.injective.eq_iff]
    rwa [← eq]
  obtain ⟨T,count,good⟩ := exists_exception_set (LinearMap.range code) u v A sets allHit
  refine ⟨T,count.trans num,?_⟩
  intro z hz f ha
  obtain ⟨_,⟨f₀,rfl⟩,_,⟨f₁,rfl⟩,he,support⟩ := good z hz (code f) ⟨f,rfl⟩ ha
  refine ⟨f₀,f₁,ellipticEncoder_injective C k shorter P distinct ?_,?_⟩
  · simpa [code] using he
  · simpa [code] using support

end EllipticCodes
