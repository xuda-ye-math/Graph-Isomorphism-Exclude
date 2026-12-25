module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Cycle

@[expose] public section

/-! # Support tests at the distinguished row of a general parent orbit -/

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

theorem position (k : ∀ i, (Work.seed (p i) (y i)).Index)
    (hk : Num Γ (fun i => (k i).val)) :
    Scan.Table Γ (fun i => (p i).x.D.base.action ((Work.seed (p i) (y i)).pos (k i))) :=
  Atom.Probe.get (l := fun i => (Work.seed (p i) (y i)).reps)
    (f := fun i => (p i).x.D.base.action) h.seeded.reps h.size (i := k) hk

theorem fixes (k : ∀ i, (Work.seed (p i) (y i)).Index)
    (hk : Num Γ (fun i => (k i).val)) (g : ∀ i, (Work.seed (p i) (y i)).K)
    (hg : Scan.Table Γ (fun i => (p i).x.D.base.action (g i).val.val)) :
    Num Γ (fun i => bit (Work.Chart.fix (p i) (y i) (k i) (g i))) := by
  have rep := h.position k hk
  let move := fun i => ((Work.part (p i) (y i)).move
    ((Work.seed (p i) (y i)).pos (k i)) (g i).val).val
  have table : Scan.Table Γ (fun i => (p i).x.D.base.action (move i)) := by
    apply Word.congr (((rep.inv h.size).mul hg h.size).mul rep h.size)
    intro i
    dsimp only [move,Joint.Section.move]
    rw [MulAut.conjNormal_apply,map_mul,map_mul,map_inv,inv_inv]
  let a := fun i => (Work.part (p i) (y i)).row
  have act := h.seen.image move table
  exact Direct.Mask.equal (x := fun i => (y i).source.toPerm (move i) (a i))
    (y := a) (act.apply (j := a) h.originRow) h.originRow

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
