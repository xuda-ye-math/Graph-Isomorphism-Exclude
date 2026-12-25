module

public import Isomorphism.SingleExponential.Auxiliary.Components.Chart
public import Isomorphism.SingleExponential.Auxiliary.Components.Branch

@[expose] public section

/-!
# Choosing the failed-orbit instruction

A singleton can use the entire comparison dimension. Its strict
decrease is inherited from the surrounding layer. For a larger orbit,
the dimension estimate includes its cardinality and suffices on its own.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open Adaptive First.Quartic.Inflation Affine.Mixed GI.Position.BudgetTest
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

namespace Failed

variable {w : Site} (a : Failed w)

theorem many (h : a.o.count ≠ 1) : 2 ≤ a.o.count := by
  have := a.q.nonempty a.o a.hf
  omega

def lone (strict : a.q.dimension < w.j.dimension) (hs : a.o.count = 1) : Lone w :=
  ⟨a,hs,strict⟩

def round (hs : a.o.count ≠ 1) : Round w := ⟨a,a.many hs⟩

variable (d : Displayed w.x) (strict : a.q.dimension < w.j.dimension)
    (S : SmallTable.Solver) {c : ℕ} (hc : 2 ≤ c)

def instruction : (entries.ordinary w.j w.x).Instruction entries.normal c :=
  if h : a.o.count = 1 then (a.lone strict h).instruction d
  else (a.round h).instruction S hc

theorem preserves (f : entries.Steps c) {j : (entries.contract f).Job}
    (hj : j ∈ (entries.contract f).requests (entries.ordinary w.j w.x)
      (a.instruction d strict S hc)) :
    entries.space (Contract.Job.node (entries.contract f) j).p ≤ w.j.env := by
  unfold instruction at hj
  split at hj
  · exact Lone.preserves _ _ f hj
  · exact Round.preserves _ _ _ f hj

section

variable {α : Type} {Γ : Context α} {w : α → Site} {f : entries.Steps c}
    (a : ∀ i, Failed (w i)) (d : ∀ i, Displayed (w i).x)
    (strict : ∀ i, (a i).q.dimension < (w i).j.dimension)

theorem handles (S : SmallTable.Solver) (hc : 2 ≤ c)
    (v : Visible (entries.encoding f) Γ (fun i => entries.ordinary (w i).j (w i).x))
    (masks : Word Γ (fun i => DomainWire.encode (d i)))
    (h : View Γ (fun i => (a i).q))
    (l : Chart Γ (fun i => (a i).q) (fun i => (a i).o)) :
    HandlesInstruction (entries.encoding f) Γ (fun i => entries.ordinary (w i).j (w i).x)
      (fun i => (a i).instruction (d i) (strict i) S hc) := by
  have p := Part.presented (fun i => (a i).toPart) v h
  have test : Num Γ (fun i => bit ((a i).o.count = 1)) := by
    apply (bit_isZero (l.rows.sub (Num.const _ 1))).congr
    intro i
    have := (a i).q.nonempty (a i).o (a i).hf
    exact congrArg bit (propext (by omega))
  apply branch (fun i => (a i).o.count = 1) test
  · let e := @Subtype.val α fun i => (a i).o.count = 1
    let b := fun i => (a (e i)).lone (strict (e i)) i.property
    have r := Lone.read b (p.reindex e) (l.reindex e)
    apply Components.congr (Lone.handles b (fun i => d (e i)) (v.reindex e) (masks.reindex e) r)
    intro i
    rw [instruction,dite_eq_left i.property]
  · let e := @Subtype.val α fun i => ¬(a i).o.count = 1
    let b := fun i => (a (e i)).round i.property
    have r := Round.ready b (p.reindex e) (l.reindex e)
    apply Components.congr (r.handles (v.reindex e) S hc)
    intro i
    rw [instruction,dite_eq_right i.property]

end
end Failed
end GI.RAM.Auxiliary.SingleExponential.Components
