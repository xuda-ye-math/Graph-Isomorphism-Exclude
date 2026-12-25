module

public import Isomorphism.LogSquared.CoordinateRAM.PointFirstRead
public import GIReduce.LogSquared.Positions.PrefixEqualizer

@[expose] public section

/-! # Run a restricted position intersection directly on the raw cells -/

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

theorem Lengths.equalize (q : ∀ i, Coupling.Pair (S i))
    (hl : Word Γ (fun i => Pullback.coset ((x i).fullAction.comp (η i)) (q i).left))
    (hr : Word Γ (fun i => Pullback.coset ((x i).fullAction.comp (η i)) (q i).right)) :
    Word Γ (fun i => Pullback.reply ((x i).fullAction.comp (η i))
      (intersections (x i).D (η i) (L i) (x i).s (hi i) (q i)).answer) := by
  let _ : ∀ i, DecidableEq (S i) := fun i => (hi i).decidableEq
  let D := fun i => ((x i).D.presentation (L i) (x i).s).domain.restrict (η i) (hi i)
  let d := fun i => (x i).places
  let u := fun i => (x i).fullAction.comp (η i)
  have hu := fun i => (x i).full_faithful.comp (hi i)
  have hw := fun i => (x i).D.lifted.ambient.subtype_injective.comp (hi i)
  have hy : Num Γ (fun i => Fintype.card (x i).D.lifted.Point) :=
    h.total.congr fun i => (Fintype.card_fin _).symm.trans (Fintype.card_congr (x i).ordered)
  refine EqualizerRAM.solve d D u hu q hl hr hw ⟨h.total,h.places,hy,B,?_,?_⟩
  · intro β Δ e inc g hg
    exact (h.pull inc).outerTable (fun i => η (e i) (g i)) hg
  · intro β Δ e inc k hk γ Θ f t he g z hg hz
    have j : Inclusion Δ Θ f := ⟨t,he⟩
    exact ((h.pull inc).pull j).compare (fun i => k (f i)) (hk.weaken j)
      (fun i => η (e (f i)) (g i)) (fun i => η (e (f i)) (z i)) hg hz

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
