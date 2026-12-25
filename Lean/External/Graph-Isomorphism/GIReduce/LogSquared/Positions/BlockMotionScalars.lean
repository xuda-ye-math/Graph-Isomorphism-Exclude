module

public import GIReduce.LogSquared.Positions.BlockMotionQuotient

@[expose] public section

/-!
# Scalar coordinates of the center of a product of full matrix rings
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

variable {I : Type} (K : I → Type) [∀ i, Field (K i)] (d : I → ℕ)
    [∀ i, NeZero (d i)]

abbrev ProductRing := ∀ i, Matrix (Fin (d i)) (Fin (d i)) (K i)

def scalars : (∀ i, K i) →+* ProductRing K d where
  toFun x i := Matrix.scalar _ (x i)
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem scalars_inj : Function.Injective (scalars K d) := by
  intro x y he
  funext i
  have h := congrArg (fun a : ProductRing K d => a i 0 0) he
  simpa [scalars,Matrix.scalar_apply] using h

omit [∀ i, NeZero (d i)] in
theorem central_iff (z : ProductRing K d) :
    z ∈ Subring.center _ ↔ ∃ x, scalars K d x = z := by
  classical
  constructor
  · intro hz
    have spec (i : I) : ∃ a, Matrix.scalar _ a = z i := by
      change z i ∈ Set.range (Matrix.scalar _)
      rw [← Matrix.center_eq_range]
      apply Subring.mem_center_iff.mpr
      intro u
      have h := congrFun (Subring.mem_center_iff.mp hz (Pi.single i u)) i
      simpa only [Pi.mul_apply,Pi.single_eq_same] using h
    choose x hx using spec
    exact ⟨x,funext hx⟩
  · rintro ⟨x,rfl⟩
    apply Subring.mem_center_iff.mpr
    intro u
    funext i
    have h : scalars K d x i ∈ Set.center _ := by
      rw [Matrix.center_eq_range]
      exact ⟨x i,rfl⟩
    exact Subring.mem_center_iff.mp h (u i)

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

