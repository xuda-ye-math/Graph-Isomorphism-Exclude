module

public import Isomorphism.LogSquared.LinkRAM.Choice

@[expose] public section

/-! # The compact solver and the three residual programs suffice -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Job.Link

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Tasks GI.Bound
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM (AuxWire)
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM
open GI.Faithful.Ordinary.Frame
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open Bilateral Equations

variable {α : Type} {k : ℕ} {d : α → ℕ} {A : Solver k} {R : α → Residual k}
    {extra : α → Bits}


def Compact (d : α → ℕ) (A : Solver k) (R : α → Residual k) (extra : α → Bits) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (c : β → Leaf d A R),
    RawPlay.Visible Δ c extra → ∀ hs : ∀ i, (c i).fits k,
    Word Δ (fun i => GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build.reply (c i).q.frame
      (Equations.small (c i).job (A (c i).v.x.d) (hs i)).1.answer)

structure Programs (d : α → ℕ) (A : Solver k) (R : α → Residual k) (extra : α → Bits) : Prop where
  compact : Compact d A R extra
  projected : RawPlay.Projected (family d A R) extra k
  linear : RawPlay.Linear (family d A R) extra k
  perfect : RawPlay.Perfect (family d A R) extra k

theorem Programs.raw (p : Programs d A R extra) :
    RawPlay.Programs (family d A R) extra k := by
  refine ⟨fun c h => (small_result c h).2,stops,?_,p.projected,p.linear,p.perfect⟩
  intro β Δ c v hs
  apply (p.compact c v hs).congr
  intro i
  unfold RawPlay.Call.output
  rw [(small_result (c i) (hs i)).1]

theorem Programs.leaves {Γ : Formula.Context α} (p : Programs d A R extra)
    (scale : Num Γ (fun i => (Scales.mk (d i)).P)) (saved : Word Γ extra) :
    RawPlay.Leaves Γ (family d A R) :=
  RawPlay.parts scale saved degree p.raw.parts

end GI.LogSquared.Wide.Wire.Job.Link
end
