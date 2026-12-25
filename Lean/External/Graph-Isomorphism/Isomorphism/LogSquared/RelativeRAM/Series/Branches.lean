module

public import Isomorphism.LogSquared.RelativeRAM.Series.Pair

@[expose] public section

/-! # Separating the two kinds of factors before computing lifts -/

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

def BranchRuns (main : GI.CFSG) (r : Rates) (b : Bool) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {p : α → Problem}, Known Γ p →
    ∀ v : ∀ i, Section (p i).x, Read Γ v →
    ∀ (a : ∀ i, Fin (v i).p.count) (g : ∀ i, (p i).x.H),
    Num Γ (fun i => (a i).val) → Scan.Table Γ (fun i => (p i).x.D.base.action (g i)) →
    (∀ i, Selected (p i).x.D.base (v i).p.action (a i) (g i)) →
    (∀ i, if b then (v i).abelian else ¬(v i).abelian) →
    Plays Γ (fun i => Stack.script ((v i).visitCalls main (p i).he r (p i).hd (a i) (g i)))
      (fun i => (p i).x.result ((v i).visit main (p i).he r (p i).hd (a i) (g i)))

theorem from_branches {main : GI.CFSG} {r : Rates}
    (ab : BranchRuns main r true) (na : BranchRuns main r false) :
    LinearRuns main r := by
  apply affine
  apply sections
  apply pairs
  intro α Γ p k v h a g ha hg chosen
  apply Plays.cases (P := fun i => (v i).abelian) h.test
  · let e := @Subtype.val α (fun i => (v i).abelian)
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact ab (k.pull inc) _ (h.pull inc) (fun i => a (e i)) (fun i => g (e i))
      (ha.reindex e) (Word.reindex hg e) (fun i => chosen (e i)) (fun i => i.property)
  let e := @Subtype.val α (fun i => ¬(v i).abelian)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  exact na (k.pull inc) _ (h.pull inc) (fun i => a (e i)) (fun i => g (e i))
    (ha.reindex e) (Word.reindex hg e) (fun i => chosen (e i)) (fun i => i.property)

end GI.LogSquared.Wide.Wire.RelativeCascade
end
