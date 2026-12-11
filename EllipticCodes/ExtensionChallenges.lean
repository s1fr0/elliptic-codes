module

public import EllipticCodes.ExactSupport
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.PowerBasis

/-! Base-field received words tested with linearly independent extension
scalars have common base-field witnesses, in the unique-erasure regime. -/

@[expose] public section

namespace EllipticCodes

variable {F E I B J : Type*} [Field F] [Field E] [Algebra F E] [Fintype J] [Fintype B]

noncomputable def mixWeights (θ : J → E) : (J → F) →ₗ[F] E where
  toFun x := ∑ j, x j • θ j
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum, smul_smul]

def baseEncoding (G : I → B → F) (c : B → F) (i : I) : F := ∑ b, G i b * c b

def extensionEncoding (G : I → B → F) (c : B → E) (i : I) : E := ∑ b, G i b • c b

/-- The independence condition on the challenge weights gives deterministic
lifting over any extension, without counting patterns. -/
theorem independent_weights_lift (G : I → B → F) (θ : J → E) (independent : LinearIndependent F θ)
    (w : I → J → F) (c : B → E)
    (uniqueOn : ∀ c' : B → E, (∀ i, extensionEncoding G c i = mixWeights θ (w i) →
      extensionEncoding G c' i = extensionEncoding G c i) → c' = c) :
    ∃ a : J → B → F, (∀ b, c b = mixWeights θ (fun j => a j b)) ∧
      ∀ i, extensionEncoding G c i = mixWeights θ (w i) ↔ ∀ j, baseEncoding G (a j) i = w i j := by
  classical
  let L := mixWeights (F := F) θ
  have inj : Function.Injective L := by
    intro x y h
    exact funext (independent.eq_coords_of_eq h)
  obtain ⟨P, hp⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have retract (x : J → F) : P (L x) = x := LinearMap.congr_fun hp x
  let a (j : J) (b : B) := P (c b) j
  have matchAt (i : I) (h : extensionEncoding G c i = L (w i)) (j : J) :
      baseEncoding G (a j) i = w i j := by
    have eq := congrFun ((congrArg P h).trans (retract (w i))) j
    simpa [extensionEncoding, baseEncoding, a, Finset.sum_apply] using eq
  let c' (b : B) := L (fun j => a j b)
  have acts (i : I) : extensionEncoding G c' i = L (fun j => baseEncoding G (a j) i) := by
    let vec (b : B) : J → F := fun j => a j b
    have vecsum : (∑ b, G i b • vec b) = (fun j => baseEncoding G (a j) i) := by
      funext j
      simp [vec, baseEncoding, Finset.sum_apply]
    rw [← vecsum, map_sum]
    simp [extensionEncoding, c', vec]
  have same : c' = c := uniqueOn c' (fun i hi => by
    rw [acts, funext (matchAt i hi), ← hi])
  refine ⟨a, fun b => congrFun same.symm b, fun i => ⟨matchAt i, ?_⟩⟩
  intro h
  simpa [same, funext h] using acts i

/-- A polynomial challenge of degree ℓ has independent weights whenever the
degree of z's minimal polynomial is greater than ℓ. -/
theorem high_degree_weights (z : E) {ℓ : ℕ} (h : ℓ < (minpoly F z).natDegree) :
    LinearIndependent F (fun i : Fin (ℓ+1) => z^(i : ℕ)) :=
  (linearIndependent_pow (K := F) z).comp (Fin.castLE h) (Fin.castLE_injective h)

end EllipticCodes
