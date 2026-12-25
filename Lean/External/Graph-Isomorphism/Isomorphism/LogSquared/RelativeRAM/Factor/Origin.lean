module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Read

@[expose] public section

/-! # Reading the distinguished row in the original, possibly intransitive table -/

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
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

theorem roster : Word Γ (fun i =>
    Codec.nat.list.put (First.Align.sourceRows (y i).p (y i).a)) := by
  apply (First.Align.Bundle.roster_word (z := fun i => Work.pair (p i) (y i))
    h.bundle_input).congr
  intro i
  exact congrArg Codec.nat.list.put
    (GI.Graph.FirstPlans.Frame.Layers.Align.roster_eq (p i).x.D.base (y i).p (y i).a
      (Work.right (p i) (y i)) (y i).c)

theorem originRow : Num Γ (fun i => (Work.part (p i) (y i)).row.val) :=
  (Restrict.atIndex_num (xs := fun i => First.Align.sourceRows (y i).p (y i).a)
    h.roster (Num.const Γ 0)).congr (fun i =>
    First.Align.source_at (y i).p (y i).a (Work.part (p i) (y i)).origin)

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
