module

public import Isomorphism.LogSquared.RelativeRAM.Table.Stage

@[expose] public section

/-! # One hierarchy iteration and its padded terminal case -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.Graph.FirstPlans.Frame.Layers (rowInput legend parentData header packet rows_eq parent_header)
variable {α : Type} {Γ : Formula.Context α} {x : α → Atlas} {z : ∀ i, (x i).Task}
    {b : ∀ i, (x i).Board (z i)}

variable {main : GI.CFSG} {r : Rates}

variable (run : CellRuns main r) (data : ContextData Γ x z)
    (input : Word Γ (fun i => (b i).word))
include run data

include input in
theorem tick :
    Plays Γ (fun i => (b i).events main r)
      (fun i => ((b i).next main r).word) := by
  have hn := Atlas.Board.rows (b := b) input
  apply Plays.cases (Fold.isLess (Num.const Γ 1) hn)
  · let f := @Subtype.val α (fun i => 1 < (b i).n)
    let h : ∀ i : {i // 1 < (b i).n}, 2 ≤ (b (f i)).n := fun i => i.property
    have step := stage (b := fun i => b (f i)) run
      (data.pull (Δ := Γ.reindex f) (e := f) ⟨id,fun _ _ => rfl⟩) (input.reindex f) h
    apply Plays.congr step
    · intro i
      rw [Atlas.Board.events,dite_eq_left (h i)]
    intro i
    rw [Atlas.Board.next,dite_eq_left (h i)]
  let f := @Subtype.val α (fun i => ¬ 1 < (b i).n)
  apply Plays.congr (Plays.done (input.reindex f))
  · intro i
    rw [Atlas.Board.events,dite_eq_right (show ¬2 ≤ (b i.val).n from i.property)]
  intro i
  rw [Atlas.Board.fixed _ _ _ i.property]
  rfl

include input in
theorem loop :
    Plays Γ (fun i => (x i).X.log ((b i).solve main r))
      (fun i => ((b i).terminal main r).word) := by
  let u := fun i j => ((b i).atStep main r j).word
  let p := fun i => (b i).script main r
  have turn : Fold.Turn Γ (fun i => (b i).n) p u := by
    intro β Δ e inc j _ seen
    apply Plays.congr (tick (b := fun i => (b (e i)).atStep main r (j i).val)
      run (data.pull inc) seen) (fun _ => rfl)
    intro i
    simp only [u,Atlas.Board.atStep,Function.iterate_succ_apply']
  have cap := input.length.add
    (Cap.fixed_power ((Num.const Γ 16).add data.source.packet.length) 14)
  have out := Plays.fold (p := p) (u := u) input (Atlas.Board.rows (b := b) input) turn cap
    (fun i j _ => (b i).bounded_word main r j)
  exact Plays.congr out (fun i => (b i).full main r) (fun _ => rfl)

end GI.LogSquared.Wide.Wire.RelativeRun
end
