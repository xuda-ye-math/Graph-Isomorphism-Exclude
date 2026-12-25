module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Turn

@[expose] public section

/-! # The action of any computed normalizer on the natural letters -/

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
open GI.Abelian.Realize GI.Height.Compute GI.Tables.Label.Decode
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

variable (c : ∀ i, Work.Chart (p i) (y i))

theorem conjugate (g : ∀ i, (p i).x.H)
    (hg : Scan.Table Γ (fun i => (p i).x.D.base.action (g i)))
    (hf : ∀ i, (Work.seed (p i) (y i)).moved (g i) = (Work.seed (p i) (y i)).T)
    (a : ∀ i, Alt (c i).m) (ha : Scan.Table Γ (fun i => (a i).val)) :
    Scan.Table Γ (fun i => ((c i).automorphism (p i) (y i) (g i) (hf i) (a i)).val) := by
  let j := fun i => (c i).lift (p i) (y i) (a i)
  let w := fun i => Work.seed (p i) (y i)
  let k := fun i => Direct.Coordinate.turnLift (w i) (g i) (hf i) (j i)
  have v := h.lift c a ha
  have t : Scan.Table Γ (fun i => (p i).x.D.base.action (k i).val.val) := by
    apply Word.congr (((hg.inv h.size).mul v h.size).mul hg h.size)
    intro i
    exact congrArg (Codec.permutation (p i).x.s).put
      (Direct.Coordinate.lift_action (w i) (g i) (hf i) (j i)).symm
  exact Word.congr (h.evaluate c k t) (fun i => congrArg
    (fun b : Alt (c i).m => (Codec.permutation (c i).m).put b.val)
    ((c i).project (p i) (y i) (g i) (hf i) (a i)))

theorem turn (g : ∀ i, (p i).x.H)
    (hg : Scan.Table Γ (fun i => (p i).x.D.base.action (g i)))
    (hf : ∀ i, (Work.seed (p i) (y i)).moved (g i) = (Work.seed (p i) (y i)).T) :
    Scan.Table Γ (fun i => (c i).rule (p i) (y i) (g i) (hf i)) := by
  have t : FactorPlay.Turning.Visible Γ (fun i => (c i).automorphism (p i) (y i) (g i) (hf i)) := by
    refine ⟨(h.chart c).1,fun i => (c i).large,?_⟩
    intro β Δ e inc
    exact (h.pull inc).conjugate (fun i => c (e i)) (fun i => g (e i))
      (Word.weaken hg inc) (fun i => hf (e i))
  exact t.table

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
