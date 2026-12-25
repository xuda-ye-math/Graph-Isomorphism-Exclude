module

public import Isomorphism.LogSquared.RelativeRAM.Series.Gather

@[expose] public section

/-! # Closing the abelian section with an ordered union and one compression -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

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

open GI.RAM.First.Quartic

namespace Section
variable {x : Fiber} (v : Section x)

variable (a : Fin v.p.count) (g : x.H)
variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)
    (r : Rates) (hd : 5 ≤ x.X.d)

theorem answer (ha : v.abelian) :
    x.result (v.visit main he r hd a g) =
      let c := fun j => x.X.output (v.trial a g j main he r hd ha)
      x.reply (shrink x.D.base (GeneratorCoset.merge (List.ofFn c))) := by
  rw [v.visit_yes a g main he r hd ha]
  simp only [Fiber.result,Sweep.Port.output,VisibleTable.gather,Query.run,Query.run_bind]
  have e := fun i => Tables.Collect.at_index none
    (fun j => v.trial a g j main he r hd ha) x.X.f
    (List.finRange v.L.reps.length) (List.mem_finRange i)
  rw [funext e]

end Section

theorem abelian (main : GI.CFSG) (r : Rates) : BranchRuns main r true := by
  intro α Γ p k v h a g ha hg _ yes
  let H : ∀ i, (v i).abelian := yes
  let data := lifts k h H
  let z := fun i => (v i).job (H i)
  let c := fun i j => (p i).x.X.output ((v i).trial (a i) (g i) j main (p i).he r (p i).hd (H i))
  have result := (packed k h H a g ha hg main r).finish
    (v := fun i => LowerOps.answer (z i)
      (shrink (z i).S.base (GeneratorCoset.merge (List.ofFn (c i))))) (by
      intro β e raw
      exact LowerOps.Data.gather (z := fun i => z (e i)) (l := fun i => List.ofFn (c (e i)))
        (data.pull e (Δ := Γ.reindex e) id (fun _ _ => rfl)) raw)
  apply result.congr
  · intro i
    dsimp only [Section.visitCalls]
    rw [dite_eq_left (H i)]
  intro i
  exact ((v i).answer (a i) (g i) main (p i).he r (p i).hd (H i)).symm

end GI.LogSquared.Wide.Wire.RelativeCascade
end
