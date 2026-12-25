module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Dispatch

@[expose] public section

/-! # Replaying a nonalternating child preserves the exact physical query log -/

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

abbrev seed := (Joint.Section.ofJob z.x.D t).seed
abbrev letters := GI.Simple.NaturalAlternating (seed z t).T

variable (main : GI.CFSG) (ha : ¬letters z t)

abbrev child := VisibleTable.child z.x.D z.x.h t z.x.hi t.fixed main z.he ha
abbrev merge := VisibleTable.merge z.x.D z.x.h z.x.fee t z.x.hi t.fixed main z.he ha

theorem trace : z.x.X.log (merge z t main ha) = z.x.X.log (child z t main ha) := by
  rw [merge,VisibleTable.merge,Sweep.Port.log,events,Query.requests,Query.requests_bind,Query.requests,List.append_nil]
  rfl

theorem value : z.x.X.output (merge z t main ha) =
    shrink z.x.D.base ((aligned z t).restore z.x.D (z.x.X.output (child z t main ha))) := by
  rw [merge,VisibleTable.merge,Sweep.Port.output,Query.run,Query.run_bind,Query.run]

end Work

variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

theorem merge (main : GI.CFSG) (ha : ∀ i, ¬Work.letters (p i) (y i))
    (step : Plays Γ (fun i => (p i).x.X.log (Work.child (p i) (y i) main (ha i)))
      (fun i => (Work.inner (p i) (y i)).result (Work.child (p i) (y i) main (ha i)))) :
    Plays Γ (fun i => (p i).x.X.log (Work.merge (p i) (y i) main (ha i)))
      (fun i => (p i).x.result (Work.merge (p i) (y i) main (ha i))) := by
  let a := fun i => (p i).x.X.output (Work.child (p i) (y i) main (ha i))
  have done := Plays.finish (v := fun i => (p i).x.reply (shrink (p i).x.D.base
      ((Work.aligned (p i) (y i)).restore (p i).x.D (a i)))) step (by
    intro β e hw
    exact (h.pull (e := e) (Δ := Γ.reindex e) ⟨id,fun _ _ => rfl⟩).compress
      (fun i => a (e i)) hw)
  exact done.congr (fun i => (Work.trace _ _ main (ha i)).symm)
    (fun i => congrArg (p i).x.reply (Work.value _ _ main (ha i)).symm)

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
