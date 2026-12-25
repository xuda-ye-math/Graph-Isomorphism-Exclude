module

public import Isomorphism.First.Quartic.Ordinary.Slices.Basic
public import Isomorphism.First.Quartic.First.Linear.Engine.Payload

@[expose] public section

/-!
# Selecting an ordinary normal section

Run the bounded descent on the supplied interval, retaining the
ordered generators at each step. The solvability flag is computed
on the section actually returned by the descent. In particular it
need not describe the original upper endpoint.
-/

namespace GI.Quartic.Large.Linear.Engine.Slices

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Layer

variable {α : Type} {Γ : Context α} {x : α → Sample} {B U : ∀ i, (x i).Slice}
    (hx : Given Γ x phase) (hb : At Γ x B) (hu : At Γ x U)

include hx in
theorem data : First.Quartic.Inflation.Plan.Data Γ (fun i => (x i).t.J) :=
  ⟨hx.n, hx.generators⟩

include hx hb hu

theorem derived : At Γ x (fun i => (B i).derived (U i)) :=
  (data hx).derived (visible hb) (visible hu)

theorem cut : At Γ x (fun i => (B i).cut (U i)) :=
  (data hx).cut (visible hb) (visible hu)

theorem included : Num Γ (fun i => First.Image.bit ((B i).group ≤ (U i).group)) :=
  (data hx).included (visible hb) (visible hu)

variable (h : ∀ i, (B i).group < (U i).group)
include h

theorem step :
    At Γ x (fun i => (First.Quartic.Inflation.Plan.pass (B := B i) ⟨U i, h i⟩).val) :=
  First.Quartic.Inflation.Plan.pass_word (B := B) (fun i => ⟨U i, h i⟩) (data hx) (visible hb) (visible hu)

theorem selected :
    At Γ x (fun i => ((B i).select (U i) (h i)).node.upper) ∧
    Num Γ (fun i => First.Image.bit
      (SolvableSection (B i).group ((B i).select (U i) (h i)).node.upper.group)) := by
  have hs : At Γ x (fun i => ((B i).select (U i) (h i)).node.upper) :=
    First.Quartic.Inflation.Plan.select_word (data hx) (visible hb) (visible hu) h
  exact ⟨hs, solvable (data hx) hb hs⟩

end GI.Quartic.Large.Linear.Engine.Slices
