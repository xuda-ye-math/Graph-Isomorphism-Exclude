module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreScene

@[expose] public section

/-! # Add and remove the numbered outer action without reordering the generators -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates
open GI.Position.Equalizer GI.RAM.ShortRead GI.RAM.QuarticProjection
attribute [local instance] pointType

variable {x : α → PointBoard} [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p)
    {S : α → Type} [∀ i, Group (S i)] [∀ i, DecidableEq (S i)]
    (η : ∀ i, S i →* (x i).D.lifted.ambient) (hi : ∀ i, Function.Injective (η i))

theorem promote (d : Lengths Γ x) :
    EqualizerRAM.Convert Γ (fun i => (x i).fullAction.comp (η i))
      (fun i => (scene (x i) (h i) (η i) (hi i)).u) := by
  refine ⟨d.total,?_⟩
  intro β Δ e t he g hg
  have l := d.pull (e := e) (Δ := Δ) ⟨t,he⟩
  have p := l.outerTable (fun i => η (e i) (g i)) hg
  apply Word.congr (block_table l.places l.total p hg)
  intro i
  exact congrArg (Codec.permutation _).put (action (x (e i)) (h (e i)) (η (e i)) (hi (e i)) (g i)).symm

theorem demote (d : Lengths Γ x) :
    EqualizerRAM.Convert Γ (fun i => (scene (x i) (h i) (η i) (hi i)).u)
      (fun i => (x i).fullAction.comp (η i)) := by
  refine ⟨d.places.add d.total,?_⟩
  intro β Δ e t he g hg
  have l := d.pull (e := e) (Δ := Δ) ⟨t,he⟩
  apply EqualizerRAM.Slots.suffix (p := fun i => (x (e i)).visibleOuter (η (e i) (g i)))
    l.places l.total
  apply Word.congr hg
  intro i
  exact congrArg (Codec.permutation _).put (action (x (e i)) (h (e i)) (η (e i)) (hi (e i)) (g i))

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
