module

public import Isomorphism.LogSquared.RelativeRAM.Series.Prepare

@[expose] public section

/-! # Submitting the conjugation action and the prepared grid on the strict suffix -/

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

include k h in
theorem lower_input (raw : Word Γ (fun i => Focus.grid (p i).x.D.base
    ((p i).x.X.output ((v i).start (a i) (g i) (j i))))) :
    Word Γ (fun i => ((v i).lower (a i) (g i) (j i) (yes i)).input) := by
  let z := fun i => (v i).job (yes i)
  have data := lifts k h yes
  exact (Fields.frame_word h.rest).append (packet_columns (fun i => (z i).S.base)
    (fun i => (z i).conj) (fun i => (p i).x.X.output ((v i).start (a i) (g i) (j i)))
    data.size data.count data.conjColumns raw)

include k h yes ha hg hj in
theorem lower_call :
    Plays Γ (fun i => Stack.script ((v i).trialCalls (a i) (g i) (j i)
        main (p i).he r (p i).hd (yes i)))
      (fun i => (p i).x.result (((v i).lower (a i) (g i) (j i) (yes i)).solve
        main (p i).he r (p i).hd)) := by
  let u := fun i => (v i).lower (a i) (g i) (j i) (yes i)
  have run := tag (prepare k h yes a g ha hg j hj)
  simp only [Section.trialCalls,Stack.script,List.map_append]
  apply Plays.bind run
  intro β e raw
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have step := lower_input (k.pull inc) (h.pull inc) (fun i => yes (e i))
    (fun i => a (e i)) (fun i => g (e i)) (fun i => j (e i)) raw
  exact ask_children (main := main) (r := r) (u := fun i => u (e i))
    (he := fun i => (p (e i)).he) (hd := fun i => (p (e i)).hd) step

end GI.LogSquared.Wide.Wire.RelativeCascade
end
