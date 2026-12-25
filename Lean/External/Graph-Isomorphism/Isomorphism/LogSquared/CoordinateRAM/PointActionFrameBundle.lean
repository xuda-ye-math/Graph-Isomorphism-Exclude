module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFramePort

@[expose] public section

/-! # The passage and scale attached to a slot layout -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.FrameScale
open GI.RAM.First.Quartic.Inflation.Affine
namespace FramePlay
open GI.Vector.Coordinates GI.Position.Batches.Mixed
variable {F G X ι I : Type} [Field F] [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {Y : Layout G X ι} {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (D : Slots F Y W)
    (B : ∀ i, Σ n : ℕ, Basis (Fin n) F (W i))
    (C : ∀ y : Subtype D.small, Σ m : ℕ, Basis (Fin m) F (Y.Small D.U (D.rows y)))

def portAt (x : Subtype D.small) : Port F (B x.val).1 where
  V := W x.val
  W := Y.Small D.U (D.rows x)
  m := (C x).1
  slot := (B x.val).2
  rep := (C x).2
  frame := D.frame x

def scaleAt : I → Fˣ := slotWeight D (fun i => (B i).2) (fun x => (C x).2)

variable (g : Y.ambient) (x : Subtype D.small)

def passageAt : Passage F (B x.val).1 (B (D.extension.π g x.val)).1 where
  target := portAt D B C x
  source := portAt D B C (sourceSlot D g x)
  step := GI.LogSquared.Coordinates.FrameScale.localStep D g x

theorem passage_value (r : Fin (B x.val).1) (s : Fin (B (D.extension.π g x.val)).1) :
    (passageAt D B C g x).entry r s =
      (motion D.extension (scaleAt D B C)).localMatrix (fun i => (B i).2) g x.val r s :=
  (moving_entry D g x (fun i => (B i).2) (fun z => (C z).2) r s).symm

end FramePlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
