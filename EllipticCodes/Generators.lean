module

public import EllipticCodes.Recovery

/-! The direct-coefficient branch of the affine-line theorem. -/

@[expose] public section

namespace EllipticCodes

open MvPolynomial

variable {F I J : Type*} [Field F] [Fintype I] [Fintype J]

/-- This construction works on all lengths and in every characteristic.  For
fixed generator count it gives the polynomial exception bound used when
the characteristic or length is too small for differential interpolation. -/
theorem generator_line_bound [Fintype F] (C₀ : Submodule F (I → F)) (g : J → I → F)
    (generate : ∀ f ∈ C₀, ∃ a : J → F, ∀ i, ∑ j, a j * g j i = f i)
    (u v : I → F) (A : ℕ) :
    ∃ T : Finset F, T.card ≤ (Fintype.card I + (Fintype.card J + 1)).choose (Fintype.card I) ∧
      ∀ z ∉ T, ∀ f ∈ C₀, A ≤ (agree f (line u v z)).card → Lifts C₀ u v z f := by
  classical
  let G (i : I) : MvPolynomial (Option J) F :=
    (∑ j, X (some j) * C (g j i)) + C (-u i) + X none * C (-v i)
  have deg (i : I) : (G i).totalDegree ≤ 1 := by
    let V := restrictTotalDegree (Option J) F 1
    have linear (t : Option J) (a : F) : X t * C a ∈ V :=
      (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul ..).trans (by simp))
    apply (mem_restrictTotalDegree _ _ _).mp
    apply V.add_mem _ (linear _ _)
    exact V.add_mem (V.sum_mem fun j _ => linear _ _)
      ((mem_restrictTotalDegree _ _ _).mpr ((totalDegree_C _).trans_le (Nat.zero_le _)))
  have describes (z : F) (f : I → F) (hf : f ∈ C₀) :
      Realizes G (agree f (line u v z)) := by
    obtain ⟨a, ha⟩ := generate f hf
    let x : Option J → F := fun t => t.elim z a
    refine ⟨x, fun i => ?_⟩
    simp [G, x, map_sum, ha, line, ← sub_eq_add_neg, sub_eq_iff_eq_add, add_comm]
  obtain ⟨T, hT, good⟩ := affine_bound_of_charts C₀ u v A 1 (fun _ : Unit => G)
    (fun _ i => deg i) (fun z f hf _ => ⟨(), describes z f hf⟩)
  exact ⟨T, by simpa using hT, good⟩

end EllipticCodes
