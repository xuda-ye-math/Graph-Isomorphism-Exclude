module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Align

@[expose] public section

/-! # Compressing the nested stabilizer in the aligned row action -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

open GI.RAM.First.Quartic GI.RAM.ShortRead
open GI.Graph.FirstPlans.Frame.Layers (columns header)
namespace Work
variable (z : Problem) (t : Request z)

abbrev localScope := (aligned z t).nested z.x.D
abbrev inner : Fiber := ⟨z.x.toAtlas,(aligned z t).acting,localScope z t,
  VisibleTable.inside z.x.D _ z.x.hi (t.fixed.trans t.kernel)⟩
abbrev restricted := (aligned z t).restricted z.x.D

theorem shift_eq (i j : Fin t.degree) :
    ((aligned z t).adjusted i j).map (GeneratorCoset.project z.x.D.base.action) =
      Adjusted.adjusted (raw z t) i j := by
  unfold Aligned.adjusted
  erw [Fixed.shift_project,map_inv]
  rfl

theorem restore (a : Answer (aligned z t).acting) :
    ((aligned z t).restore z.x.D a).map (GeneratorCoset.project z.x.D.base.action) =
      Fixed.shift (raw z t).shift (a.map (GeneratorCoset.project (localScope z t).base.action)) := by
  rw [Aligned.restore,Fixed.shift_project]
  exact congrArg (Fixed.shift (raw z t).shift) (((aligned z t).scope z.x.D).send_project a)

end Work

variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

theorem nested : Scan.Batch Γ (fun i => columns (Work.localScope (p i) (y i)).base
    (Work.aligned (p i) (y i)).action) := by
  let A := fun i => Work.aligned (p i) (y i)
  have hd := Adjusted.header_word h.extended
  have first := Adjusted.reduced_word
    (fun i => Adjusted.of_scope ((A i).scope (p i).x.D) (A i).action) hd
  have mid : Word Γ (fun i => header ((A i).scope (p i).x.D).base (A i).action) :=
    h.size.put.append (h.degree.put.append first)
  exact Adjusted.reduced_word (fun i => Adjusted.of_scope (Work.localScope (p i) (y i))
    (A i).action) mid

theorem shifted : Word Γ (fun i => Focus.grid (p i).x.D.base
    (Work.aligned (p i) (y i)).adjusted) := by
  apply (Adjusted.adjusted_word (v := fun i => Work.raw (p i) (y i)) h.raw).congr
  intro i
  exact congrArg (Tables.Packet.matrixCodec (p i).x.s (y i).degree).put
    (funext fun a => funext fun b => (Work.shift_eq (p i) (y i) a b).symm)

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
