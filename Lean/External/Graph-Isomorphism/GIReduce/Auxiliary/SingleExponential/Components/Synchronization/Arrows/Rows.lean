module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Choose

@[expose] public section

/-!
# Rows of the saturated operator space

Concatenate the images of the given spanning rows under the inverse
representatives, in their displayed order. This works with repeated
transversal entries and with linearly dependent rows.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.FiniteAlgebra GI.Position.Batches Module

variable {F H E : Type} [Field F] [Group H] [Ring E] [Algebra F E]
    (a : H →* E ≃ₐ[F] E) (xs : List E) (l : List H)

def translateRows : List E :=
  l.flatMap fun g => xs.map (a g⁻¹).toLinearMap

theorem translateRows_span :
    rowSpan F (translateRows a xs l) = translates a (rowSpan F xs) l := by
  induction l with
  | nil => simp [translateRows, rowSpan, translates]
  | cons g l ih =>
    rw [show translateRows a xs (g :: l) =
      xs.map (a g⁻¹).toLinearMap ++ translateRows a xs l by rfl,
      Transport.rowSpan_append, row_span_map, ih]
    rfl

theorem total_rows (V : Submodule F E) (hx : rowSpan F xs = V)
    (cover : ∀ g, ∃ r ∈ l, g * r⁻¹ ∈ commutator H)
    (inv : ∀ g ∈ commutator H, ∀ t ∈ V, a g t ∈ V) :
    rowSpan F (translateRows a xs l) = total a V := by
  rw [translateRows_span, hx, translates_eq a V l cover inv]

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
