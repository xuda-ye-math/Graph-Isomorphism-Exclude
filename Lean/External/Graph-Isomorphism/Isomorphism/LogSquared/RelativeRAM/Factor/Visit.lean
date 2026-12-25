module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Direct

@[expose] public section

/-! # One player serves both nonabelian entry points -/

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

variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

abbrev request {x : Fiber} (v : RelativeCascade.Section x) (a : Fin v.p.count) (g : x.H)
    (hn : ¬v.abelian) : RelativeJob x :=
  ⟨Tables.Fixed.Job.ofFactor v.K hn v.ρ v.kernel a g v.M,v.fixed,v.legal⟩

theorem visit_eq {x : Fiber} (v : RelativeCascade.Section x)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1) (hd : 5 ≤ x.X.d)
    (a : Fin v.p.count) (g : x.H) (hn : ¬v.abelian) :
    v.visit main he r hd a g =
      VisibleTable.run x.D x.h x.fee main he (request v a g hn) x.hi v.fixed r hd x.hk (v.narrow.1 hn) := by
  dsimp only [RelativeCascade.Section.visit,VisibleTable.visit]
  rw [dite_eq_right hn]

theorem active (run : Runs main r) : RelativeCascade.BranchRuns main r false := by
  intro α Γ p k v h a g ha hg chosen hn
  let H : ∀ i, ¬(v i).abelian := hn
  let task := fun i => request (v i) (a i) (g i) (H i)
  have data : Data Γ p task :=
    ⟨k,h.packet,h.low,h.high,ha,hg,chosen,fun i => (v i).rows⟩
  apply (RelativeCascade.tag (run data (fun i => (v i).narrow.1 (H i)))).congr
  · intro i
    dsimp only [RelativeCascade.Section.visitCalls]
    rw [dite_eq_right (H i),visit_eq _ _ _ _ _ (H i)]
  intro i
  rw [visit_eq _ _ _ _ _ (H i)]

theorem linear (run : Runs main r) : LinearRuns main r :=
  RelativeCascade.from_branches (RelativeCascade.abelian main r) (active run)

theorem cells (run : Runs main r) : CellRuns main r :=
  cells_of_cases (linear run) (simple run)

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
