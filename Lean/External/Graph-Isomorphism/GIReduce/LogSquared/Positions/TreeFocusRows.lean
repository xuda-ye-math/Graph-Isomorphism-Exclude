module

public import GIReduce.LogSquared.Positions.TreeFocus

@[expose] public section

/-!
# Restriction of a row and its dual tests along the batch embedding
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
namespace Focus
variable {G H I : Type} [Group G] [Group H] (A : Named G I)
    (φ : H →* G) (B : Finset I)

theorem at_form (u : (names A φ B).Forms) (h : H) :
    h ∈ (names A φ B).atForm u ↔ φ h ∈ A.atForm (form A φ B u) := by
  change ((A.action u.1.val).act (φ h⁻¹)).dualMap u.2 = u.2 ↔
    ((A.action u.1.val).act (φ h)⁻¹).dualMap u.2 = u.2
  rw [map_inv]

theorem row_iff (x : (names A φ B).Frame) (h : H) :
    h ∈ (names A φ B).row x ↔ φ h ∈ A.row (widen A φ B x) := by
  rw [Named.row_eq,Named.row_eq,Subgroup.mem_inf,Subgroup.mem_inf,
    Tests.mem,Tests.mem,Tests.mem,Tests.mem]
  constructor
  · rintro ⟨hv,hd⟩
    constructor
    · intro v hm
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      exact hv _ hu
    · intro v hm
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      exact (at_form A φ B u h).mp (hd _ hu)
  · rintro ⟨hv,hd⟩
    exact ⟨fun u hu => hv _ (List.mem_map_of_mem (f := vector A φ B) hu),
      fun u hu => (at_form A φ B u h).mpr (hd _ (List.mem_map_of_mem (f := form A φ B) hu))⟩

theorem movement [Fintype I] [DecidableEq I] (Y : Subgroup H) :
    (names A φ B).movement Y ≤ A.movement (Y.map φ) := by
  let w := fun i => Movement.amount (A.action i) (Y.map φ)
  have hl : ∑ i : B, w i.val ≤ ∑ i, w i := by
    rw [← Finset.sum_subtype B (p := fun i => i ∈ B) (fun _ => Iff.rfl) w]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  simp only [w,Movement.along] at hl
  simp only [Named.movement,Movement.along]
  exact hl

end Focus
end Batch

end Mixed
end GI.LogSquared.Positions
end

