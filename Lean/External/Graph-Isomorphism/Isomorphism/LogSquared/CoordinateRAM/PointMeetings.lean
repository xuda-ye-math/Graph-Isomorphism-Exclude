module

public import Isomorphism.LogSquared.CoordinateRAM.PointEqualizer
public import Isomorphism.LogSquared.CoordinateRAM.PointNameFinish

@[expose] public section

/-! # Compute the ambient and name-stabilizer intersections with no extra block of points -/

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
attribute [local instance] pointType ambientEq
variable [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : Lengths Γ x)
    (B : ∃ m, Num Γ m ∧ ∀ i, 2 ^ Fintype.card (x i).X ≤ m i)
    (L : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p)
    {S : α → Type} [∀ i, Group (S i)]
    (η : ∀ i, S i →* (x i).D.lifted.ambient) (hi : ∀ i, Function.Injective (η i))

include h B

theorem Lengths.ambientMeet (q : ∀ i, Coupling.Pair (x i).D.lifted.ambient)
    (hl : Word Γ (fun i => Pullback.coset (x i).fullAction (q i).left))
    (hr : Word Γ (fun i => Pullback.coset (x i).fullAction (q i).right)) :
    Word Γ (fun i => Solvable.reply (x i).fullAction
      (onAmbient (x i).D (L i) (x i).s (q i)).answer) := by
  let D := fun i => ((x i).D.presentation (L i) (x i).s).domain
  let d := fun i => (x i).places
  let u := fun i => (x i).fullAction
  have hy : Num Γ (fun i => Fintype.card (x i).D.lifted.Point) :=
    h.total.congr fun i => (Fintype.card_fin _).symm.trans (Fintype.card_congr (x i).ordered)
  refine EqualizerRAM.solve d D u (fun i => (x i).full_faithful) q hl hr
    (fun i => (x i).D.lifted.ambient.subtype_injective) ⟨h.total,h.places,hy,B,?_,?_⟩
  · intro β Δ e inc g hg
    exact (h.pull inc).outerTable g hg
  · intro β Δ e inc k hk γ Θ f t he g z hg hz
    have j : Inclusion Δ Θ f := ⟨t,he⟩
    exact ((h.pull inc).pull j).compare (fun i => k (f i)) (hk.weaken j) g z hg hz

theorem Lengths.nameMeet (q : ∀ i, Coupling.Pair (x i).fixedGroup)
    (hl : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (q i).left))
    (hr : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (q i).right)) :
    Word Γ (fun i => Solvable.reply (x i).stabilizerAction
      (namesIntersection (x i).D (L i) (x i).s (q i)).answer) :=
  h.equalize B L (fun i => namedMap (x i).D (x i).upper.subtype)
    (fun i => (x i).upper.subtype_injective.comp (x i).fixedGroup.subtype_injective) q hl hr

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
