module

public import Isomorphism.LogSquared.RelativeRAM.Series.Constraints

@[expose] public section

/-! # Reading the entire abelian subproblem by iterated intersection -/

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

include k h ha hg hj yes in
theorem prepare :
    Plays Γ (fun i => (p i).x.X.log ((v i).start (a i) (g i) (j i)))
      (fun i => Focus.grid (p i).x.D.base
        ((p i).x.X.output ((v i).start (a i) (g i) (j i)))) := by
  let terms := fun i => LowerOps.conditions ((v i).job (yes i))
    (a i) ((v i).dest (g i) (j i))
  let call := fun i b c => (p i).x.conjunction (terms i b c)
  apply Sweep.grid (x := fun i => (p i).x.X) (ready k h yes) (fun i => (p i).x.D.base) call
  intro β Δ e port value b c hb hc
  have inc : Inclusion Γ Δ e := ⟨port,value⟩
  exact constraints (k.pull inc) (h.pull inc) (fun i => yes (e i))
    (fun i => a (e i)) (fun i => g (e i)) (ha.weaken inc) (Word.weaken hg inc)
    (fun i => j (e i)) (hj.weaken inc) b c hb hc

end GI.LogSquared.Wide.Wire.RelativeCascade
end
