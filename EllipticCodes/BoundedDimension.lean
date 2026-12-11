module

public import EllipticCodes.Messages
public import EllipticCodes.Generators
public import Mathlib.Data.Nat.Choose.Bounds

/-! Exact-support list and affine bounds on the full prescribed elliptic code
in the bounded-dimension branch of the main theorem. -/

@[expose] public section

namespace EllipticCodes

open Polynomial

variable {F ι : Type*} [Field F] [Fintype ι] (W : WeierstrassCurve.Affine F)

noncomputable def ellipticEncoder (k : ℕ)
    (P : ι → {xy : F × F // W.Equation xy.1 xy.2}) : Message F k →ₗ[F] (ι → F) :=
  (LinearMap.pi fun i => (pointEval W (P i)).toLinearMap).comp (messageFunction W k)

theorem ellipticEncoder_injective (k : ℕ) (shorter : k < Fintype.card ι)
    (P : ι → {xy : F × F // W.Equation xy.1 xy.2}) (distinct : Function.Injective P) :
    Function.Injective (ellipticEncoder W k P) := by
  intro f g he
  apply messageFunction_injective W k
  apply unique_on_positions W P distinct ((messageFunction_range W k _).mp ⟨f,rfl⟩)
    ((messageFunction_range W k _).mp ⟨g,rfl⟩) Finset.univ (by simpa using shorter)
  exact fun i _ => congrFun he i

/-- Absolute bounds independent of the field size for the two combinatorial
conclusions of the main theorem. When k is bounded, both are polynomial in n. -/
theorem elliptic_bounded_dimension [Fintype F] {k A : ℕ} (hk : 0 < k)
    (shorter : k < Fintype.card ι) (gap : k < A)
    (P : ι → {xy : F × F // W.Equation xy.1 xy.2}) (distinct : Function.Injective P) :
    (∀ w : ι → F, ∃ list : Finset W.CoordinateRing, list.card ≤ (Fintype.card ι)^(k+1) ∧
      ∀ f, f ∈ list ↔ PoleBound W k f ∧ A ≤ (agree (fun i => pointEval W (P i) f) w).card) ∧
    (∀ u v : ι → F, ∃ T : Finset F, T.card ≤ (Fintype.card ι + 1)^(k+1) ∧
      ∀ z ∉ T, ∀ f : Message F k, A ≤ (agree (ellipticEncoder W k P f) (line u v z)).card →
        ∃ f₀ f₁ : Message F k, f = f₀ + z • f₁ ∧ ∀ i,
          (ellipticEncoder W k P f i = line u v z i ↔
            ellipticEncoder W k P f₀ i = u i ∧ ellipticEncoder W k P f₁ i = v i)) := by
  classical
  constructor
  · intro w
    obtain ⟨list, count, spec⟩ := elliptic_erasure_list W P distinct w k A gap
    exact ⟨list, count.trans (Nat.choose_le_pow ..), spec⟩
  · intro u v
    let E := ellipticEncoder W k P
    let b := degreeLT.basisProd F (k/2+1) ((k-1)/2)
    let gens := fun j => E (b j)
    have generate : ∀ f ∈ LinearMap.range E, ∃ a : Fin (k/2+1+(k-1)/2) → F, ∀ i, ∑ j, a j * gens j i = f i := by
      rintro _ ⟨x, rfl⟩
      refine ⟨b.repr x, fun i => ?_⟩
      have h := congrArg (fun y => E y i) (b.sum_repr x)
      change E (∑ j, (b.repr x) j • b j) i = E x i at h
      simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gens] using h
    obtain ⟨T, bound, good⟩ := generator_line_bound (LinearMap.range E) gens generate u v A
    have dim : k/2+1+(k-1)/2 = k := by omega
    simp only [Fintype.card_fin, dim] at bound
    rw [Nat.choose_symm_add] at bound
    refine ⟨T, bound.trans ?_, ?_⟩
    · have h := Nat.choose_le_sub_pow (Fintype.card ι + (k+1)) (k+1)
      rwa [show Fintype.card ι + (k+1) + 1 - (k+1) = Fintype.card ι + 1 by omega] at h
    · intro z hz f ha
      obtain ⟨_, ⟨f₀,rfl⟩, _, ⟨f₁,rfl⟩, he, support⟩ := good z hz (E f) ⟨f,rfl⟩ ha
      refine ⟨f₀, f₁, ellipticEncoder_injective W k shorter P distinct ?_, ?_⟩
      · simpa [E] using he
      · simpa [E] using support

end EllipticCodes
