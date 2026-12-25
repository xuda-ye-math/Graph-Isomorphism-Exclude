module

public import Isomorphism.LogSquared.RelativeRAM.Series.Square

@[expose] public section

/-! # Issuing the parent request exactly once after the last entry -/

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

variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
variable {v : ∀ i, Section (p i).x}

theorem ask_children {x : α → Fiber} {u : ∀ i, Node (x i)}
    {he : ∀ i, max GI.LogSquared.Models.orderPower 32 ≤ (x i).X.w+1}
    {hd : ∀ i, 5 ≤ (x i).X.d} (hw : Word Γ (fun i => (u i).input)) :
    Plays Γ (fun i => Stack.script [child main (he i) r (hd i) (u i)])
      (fun i => (x i).result ((u i).solve main (he i) r (hd i))) :=
  Plays.ask ((Word.bit Γ true).append hw) _

theorem sections (run : PairRuns main r) : SectionRuns (actual main r) := by
  intro α Γ p k v input
  have h := read (v := v) input
  let parent := fun i => (v i).upper main (p i).he r (p i).hd
  have seq := Plays.bind (r := fun i => Stack.script
      [child main (p i).he r (p i).hd (parent i)])
    (v := fun i => (p i).x.result ((parent i).solve main (p i).he r (p i).hd))
    (square run k h) (by
      intro β f raw
      have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
      exact ask_children (main := main) (r := r) (u := fun i => parent (f i))
        (he := fun i => (p (f i)).he) (hd := fun i => (p (f i)).hd)
        (parent_request (p := fun i => p (f i)) (main := main) (r := r) (h.pull inc) raw))
  apply seq.congr
  · intro i
    simp only [actual,Section.calls,Stack.script,List.map_append]
    rfl
  intro i
  change _ = (p i).x.result (((v i).grid main (p i).he r (p i).hd).bind
    ((v i).next main (p i).he r (p i).hd (v i).p.action (v i).p.kernel))
  simp only [Fiber.result,Sweep.Port.output,Query.run_bind]
  rfl

end GI.LogSquared.Wide.Wire.RelativeCascade
end
