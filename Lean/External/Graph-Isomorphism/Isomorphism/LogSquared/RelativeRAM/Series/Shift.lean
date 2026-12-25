module

public import Isomorphism.LogSquared.RelativeRAM.Series.Lower

@[expose] public section

/-! # Shifting completed lower replies by the target element -/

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
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
variable {v : ∀ i, Section (p i).x}

variable (k : Known Γ p) (h : Read Γ v) (yes : ∀ i, (v i).abelian)
    (a : ∀ i, Fin (v i).p.count) (g : ∀ i, (p i).x.H)
    (ha : Num Γ (fun i => (a i).val)) (hg : Scan.Table Γ (fun i => (p i).x.D.base.action (g i)))
    (j : ∀ i, (v i).L.Index) (hj : Num Γ (fun i => (j i).val))

variable (main : GI.CFSG) (r : Rates)

include k h yes ha hg hj in
theorem trial :
    Plays Γ (fun i => Stack.script ((v i).trialCalls (a i) (g i) (j i)
        main (p i).he r (p i).hd (yes i)))
      (fun i => (p i).x.result ((v i).trial (a i) (g i) (j i)
        main (p i).he r (p i).hd (yes i))) := by
  let z := fun i => (v i).job (yes i)
  let u := fun i => (v i).lower (a i) (g i) (j i) (yes i)
  let c := fun i => (p i).x.X.output ((u i).solve main (p i).he r (p i).hd)
  have data := lifts k h yes
  have hg' : Scan.Table Γ (fun i => (z i).v (g i)) := hg
  have ht := LowerOps.Data.target (z := z) data (u := g) (j := j) hg' hj
  apply (lower_call k h yes a g ha hg j hj main r).finish
  intro β e raw
  have d := data.pull e (Δ := Γ.reindex e) id (fun _ _ => rfl)
  have sh := LowerOps.Data.shift (z := fun i => z (e i)) d
    (u := fun i => (v (e i)).dest (g (e i)) (j (e i))) (c := fun i => c (e i))
    (Word.reindex ht e) raw
  apply Word.congr sh
  intro i
  simp only [Fiber.result,Sweep.Port.output,Section.trial,VisibleTable.trial,Query.run_bind,Query.run]
  rfl

end GI.LogSquared.Wide.Wire.RelativeCascade
end
