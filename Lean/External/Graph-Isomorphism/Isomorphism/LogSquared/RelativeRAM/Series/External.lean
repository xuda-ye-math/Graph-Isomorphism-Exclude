module

public import Isomorphism.LogSquared.RelativeRAM.Series.Uniform

@[expose] public section

/-! # Labelling external exchanges without changing the reply tape -/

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

def outside (l : Script) := l.map external

theorem outside_log (l : Script) : (outside l).flatMap Call.log = l := by
  induction l with
  | nil => rfl
  | cons e l ih => exact congrArg (List.cons e) ih

theorem outside_weight (l : Script) : Stack.weight (outside l) = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    change 0 + Stack.weight (outside l) = 0
    exact Nat.zero_add _ |>.trans ih

theorem untag {l : Script} {w v : Bits} {b : Bool}
    (h : Served (Stack.script (outside l)) w b v) :
    ∃ u, Served l w b u ∧ v = (if b then u else false :: u) := by
  induction l generalizing w with
  | nil =>
    cases h
    exact ⟨_,.endOf _,rfl⟩
  | cons e l ih =>
    obtain ⟨q,r⟩ := e
    change Served ((false::q,r)::Stack.script (outside l)) w b v at h
    cases h with
    | ask => exact ⟨_,.ask _ _ _,rfl⟩
    | read _ _ g =>
      obtain ⟨u,hu,hv⟩ := ih g
      exact ⟨u,.read _ _ hu,hv⟩

theorem tag {l : α → Script} {y : α → Bits} (h : Plays Γ l y) :
    Plays Γ (fun i => Stack.script (outside (l i))) y := by
  intro β f w v b seen hw
  choose u ok eq using fun i => untag (seen i)
  have t := h f ok hw
  apply Word.congr (t.iteTop ((Word.const _ [true,false]).append
    (t.drop (Num.const _ 1))) t)
  intro i
  rw [eq i]
  cases hb : b i <;> rfl

end GI.LogSquared.Wide.Wire.RelativeCascade
end
