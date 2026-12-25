module

public import Isomorphism.LogSquared.RelativeRAM.Series.Shift

@[expose] public section

/-! # Packing all shifted trial answers in their original order -/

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


variable (main : GI.CFSG) (r : Rates)

include k h yes ha hg in
theorem packed :
    let c := fun i j => (p i).x.X.output ((v i).trial (a i) (g i) j
      main (p i).he r (p i).hd (yes i))
    Plays Γ (fun i => Stack.script ((v i).trials (a i) (g i)
        main (p i).he r (p i).hd (yes i)))
      (fun i => LowerOps.answers ((v i).job (yes i)) (List.ofFn (c i))) := by
  intro c
  let l := fun i j => Stack.script ((v i).trialCalls (a i) (g i) j
    main (p i).he r (p i).hd (yes i))
  have cells : Batch.Cells Γ l (fun i j => (p i).x.reply (c i j)) := by
    intro β Δ e port value j hj
    have inc : Inclusion Γ Δ e := ⟨port,value⟩
    exact trial (k.pull inc) (h.pull inc) (fun i => yes (e i))
      (fun i => a (e i)) (fun i => g (e i)) (ha.weaken inc) (Word.weaken hg inc) j hj main r
  apply (Plays.vector (ready k h yes) cells).congr
  · intro i
    rw [Section.trials,Stack.script,List.map_flatMap]
    rfl
  intro i
  rw [LowerOps.answers,List.map_ofFn]
  exact Batch.packed_codec (Payload.cosetCodec (p i).x.s).option
    (fun j => (c i j).map (GeneratorCoset.project (p i).x.D.base.action))

end GI.LogSquared.Wide.Wire.RelativeCascade
end
