module

public import Isomorphism.LogSquared.RelativeRAM.Series.Action

@[expose] public section

/-! # Computing all parent entries in the prescribed pair order -/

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

def PairRuns (main : GI.CFSG) (r : Rates) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {p : α → Problem}, Known Γ p →
    ∀ v : ∀ i, Section (p i).x, Read Γ v →
    Batch.Pairs Γ (fun i a b => Stack.script ((v i).aligned main (p i).he r (p i).hd a b))
      (fun i a b => (p i).x.result ((v i).align main (p i).he r (p i).hd a b))

variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
variable {v : ∀ i, Section (p i).x}

theorem square (run : PairRuns main r) (k : Known Γ p) (h : Read Γ v) :
    Plays Γ (fun i => Stack.script ((v i).matrixCalls main (p i).he r (p i).hd))
      (fun i => Focus.grid (p i).x.D.base
        ((p i).x.X.output ((v i).grid main (p i).he r (p i).hd))) := by
  apply (Plays.square h.parents (run k v h)).congr
  · intro i
    rw [Stack.script,Section.matrixCalls,List.map_flatMap]
    rfl
  intro i
  rw [← Batch.packed_grid]
  simp only [Sweep.Port.output,Section.grid,Series.matrix_apply]
  rfl

theorem parent_request (h : Read Γ v)
    (raw : Word Γ (fun i => Focus.grid (p i).x.D.base
      ((p i).x.X.output ((v i).grid main (p i).he r (p i).hd)))) :
    Word Γ (fun i => ((v i).upper main (p i).he r (p i).hd).input) :=
  (Fields.frame_word h.rest).append (packet_columns (fun i => (p i).x.D.base)
    (fun i => (v i).p.action) (fun i => (p i).x.X.output ((v i).grid main (p i).he r (p i).hd))
    h.scope.degree h.parents h.induced raw)

end GI.LogSquared.Wide.Wire.RelativeCascade
end
