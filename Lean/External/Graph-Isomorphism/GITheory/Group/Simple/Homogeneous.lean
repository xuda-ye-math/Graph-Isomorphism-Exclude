module

public import GITheory.Group.Simple.Permutation

@[expose] public section

/-!
# Uniformity under transitive factor permutations

A permutation of the domain that induces an automorphism of the
acting product takes the stabilizer to the stabilizer of its image.
Transitivity of the product then moves the image back while preserving
the set of full coordinates.
-/

namespace GI.Simple

variable {ι T X : Type*} [Group T]

def Intertwines (ρ : RightAction (ι → T) X) (w : Equiv.Perm X) (e : MulAut (ι → T)) : Prop :=
  ∀ x g, w (ρ.act x g) = ρ.act (w x) (e g)

def TransitiveFactors (ρ : RightAction (ι → T) X) : Prop :=
  ∀ i j, ∃ w e, Intertwines ρ w e ∧ Moves e i j

variable {ρ : RightAction (ι → T) X} {w : Equiv.Perm X} {e : MulAut (ι → T)} {i j : ι}

/-- Translate a normalizing permutation by an element of the product
to obtain one fixing the given point and inducing the same movement
of the factor under consideration. -/
theorem fix_point (ht : ρ.Transitive) (x : X) (hw : Intertwines ρ w e) (hm : Moves e i j) :
    ∃ w' e', Intertwines ρ w' e' ∧ Moves e' i j ∧ w' x = x := by
  obtain ⟨a, ha⟩ := ht (w x) x
  refine ⟨ρ.actEquiv a * w, MulAut.conj a⁻¹ * e, ?_, hm.mul ?_, ha⟩
  · intro y g
    change ρ.act (w (ρ.act y g)) a = ρ.act (ρ.act (w y) a) (a⁻¹ * e g * a⁻¹⁻¹)
    rw [hw, ← ρ.act_mul, ← ρ.act_mul, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  · intro g
    exact Subgroup.mem_normalizer_iff.mp
      (show a⁻¹ ∈ Subgroup.normalizer (factor T j) by
        rw [Subgroup.normalizer_eq_top_iff.mpr (supported_normal _)]
        exact Subgroup.mem_top _) g

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem full_transport (hw : Intertwines ρ w e) (hm : Moves e i j) {x : X} (hx : w x = x)
    (hi : Function.Surjective (projection (ρ.stabilizer x) i)) :
    Function.Surjective (projection (ρ.stabilizer x) j) := by
  intro t
  obtain ⟨g, hg⟩ := e.surjective (fun _ => t)
  obtain ⟨a, ha⟩ := hi (g i)
  have he : e a.val ∈ ρ.stabilizer x := by
    have h := hw x a.val
    rw [(ρ.mem_stabilizer x _).mp a.property, hx] at h
    exact h.symm
  exact ⟨⟨_, he⟩, (hm.coordinate_eq a.val g ha).trans (congrFun hg j)⟩

theorem full_or_proper (ht : ρ.Transitive) (hf : TransitiveFactors ρ) (x : X) :
    (∀ i, Function.Surjective (projection (ρ.stabilizer x) i)) ∨
      (∀ i, ¬ Function.Surjective (projection (ρ.stabilizer x) i)) := by
  by_cases h : ∃ i, Function.Surjective (projection (ρ.stabilizer x) i)
  · obtain ⟨i, hi⟩ := h
    left
    intro j
    obtain ⟨w, e, hw, hm⟩ := hf i j
    obtain ⟨_, _, hw', hm', hx⟩ := fix_point ht x hw hm
    exact full_transport hw' hm' hx hi
  · exact Or.inr fun i hi => h ⟨i, hi⟩

end GI.Simple
