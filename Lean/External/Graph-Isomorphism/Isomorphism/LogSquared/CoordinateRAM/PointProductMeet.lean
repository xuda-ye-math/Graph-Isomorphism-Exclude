module

public import Isomorphism.LogSquared.CoordinateRAM.PointMeetings

@[expose] public section

/-! # Read intersections of the supported part and its complement in the same representation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.Position.Equalizer GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates
open GI.RAM.ShortRead
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq
variable [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : Lengths Γ x)
    (B : ∃ m, Num Γ m ∧ ∀ i, 2 ^ Fintype.card (x i).X ≤ m i)
    (L : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p)
    {S : α → Type} [∀ i, Group (S i)]
    (η : ∀ i, S i →* (x i).D.lifted.ambient) (hi : ∀ i, Function.Injective (η i))

include h B

variable {F V : α → Type} [∀ i, Field (F i)] [∀ i, AddCommGroup (V i)]
    [∀ i, Module (F i) (V i)]
    (M : ∀ i, LineModel (x i).A (F i) (V i))
    (v : ∀ i, V i) (J : ∀ i, Short (x i).A (x i).w (x i).u (r i))

abbrev productAction (i : α) :=
  (x i).fullAction.comp (togetherMap (x i).D (η i) ((x i).D.context (M i)) (v i) (J i))

theorem Lengths.productMeet
    (q : ∀ i, Coupling.Pair (productPair (x i).D (η i) ((x i).D.context (M i)) (v i) (J i)))
    (hl : Word Γ (fun i => Pullback.coset (productAction η M v J i) (q i).left))
    (hr : Word Γ (fun i => Pullback.coset (productAction η M v J i) (q i).right)) :
    Word Γ (fun i => Solvable.reply (productAction η M v J i)
      (onProduct (x i).D (η i) ((x i).D.context (M i)) (v i) (J i) (L i) (x i).s (q i)).answer) :=
  h.equalize B L (fun i => togetherMap (x i).D (η i) ((x i).D.context (M i)) (v i) (J i))
    (fun i => together_injective (x i).D (η i) ((x i).D.context (M i)) (v i) (J i)) q hl hr

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
