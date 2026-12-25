module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Realize

@[expose] public section

/-! # Generating the two projected columns without a transitivity promise -/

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
open GI.RAM.First.Direct
open GI.Quartic.TableRAM.Primitive (extensionPairs)
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

theorem parent : Scan.Batch Γ (fun i =>
    columns (Work.part (p i) (y i)).parentBase (Work.part (p i) (y i)).action) := by
  have hd := Adjusted.header_word h.extended
  have m := Adjusted.reduced_word (fun i => Adjusted.of_scope
    ((Work.aligned (p i) (y i)).scope (p i).x.D) (Work.aligned (p i) (y i)).action)
    hd
  exact m

theorem rows : PermList Γ (fun i =>
    (Work.part (p i) (y i)).rowBase.gens.map (Work.part (p i) (y i)).rowBase.action) :=
  Direct.Extension.compressed (fun i => (Work.part (p i) (y i)).parentBase)
    (fun i => (Work.part (p i) (y i)).action)
    (fun i => (Work.part (p i) (y i)).origin) h.size h.degree (Num.const Γ 0) h.parent

theorem extension : Scan.Batch Γ (fun i => (Work.part (p i) (y i)).extension.gens.map
    (fun g => ((p i).x.D.base.action g.val.1.val,(p i).x.D.base.action g.val.2.val))) := by
  let u := fun i => Work.part (p i) (y i)
  have shift := Direct.Extension.withIdentity (fun i => (y i).factor.upper)
    (fun i => (p i).x.D.base.action) h.size h.size h.high
  have diagonal := Direct.Extension.paired (fun i => (u i).rowBase.gens)
    (fun i => (u i).rowBase.action) (fun i => (u i).rowBase.action) h.size h.size h.rows h.rows
  exact Word.congr (Direct.Extension.append shift diagonal) fun i =>
    congrArg (Tables.Packet.columnCodec _ _).list.put (extensionPairs (u i)).symm

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
