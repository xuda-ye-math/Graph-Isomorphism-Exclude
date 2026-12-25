module

public import Isomorphism.SingleExponential.Auxiliary.Components.Seed
public import Isomorphism.SingleExponential.Auxiliary.Components.Witness

@[expose] public section

/-!
# Independent comparisons before endpoint synchronization

The success continuation obtains the proved independent comparisons.
On failure the first offending pair determines a complete instruction,
with all movement queries and their replay accounted for.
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

namespace Part

variable {c : ℕ} {w : Site} (a : Part w) (d : Displayed w.x)
    (strict : a.q.dimension < w.j.dimension) (S : SmallTable.Solver) (hc : 2 ≤ c)

abbrev Next := a.q.individual → (entries.ordinary w.j w.x).Instruction entries.normal c

abbrev failure (e : ¬a.q.individual) := a.failed (a.q.bad e) (a.q.failed e)

open scoped Classical in
def route (next : a.Next (c := c)) : (entries.ordinary w.j w.x).Instruction entries.normal c :=
  if e : a.q.individual then next e else (a.failure e).instruction d strict S hc

theorem preserves (next : a.Next (c := c)) (f : entries.Steps c)
    (success : ∀ e j, j ∈ (entries.contract f).requests (entries.ordinary w.j w.x) (next e) →
      entries.space (Contract.Job.node (entries.contract f) j).p ≤ w.j.env)
    {j : (entries.contract f).Job}
    (hj : j ∈ (entries.contract f).requests (entries.ordinary w.j w.x)
      (a.route d strict S hc next)) :
    entries.space (Contract.Job.node (entries.contract f) j).p ≤ w.j.env := by
  unfold route at hj
  split at hj
  · exact success _ j hj
  · exact Failed.preserves _ _ _ _ _ f hj

section

variable {α : Type} {Γ : Context α} {w : α → Site} {f : entries.Steps c}
    (a : ∀ i, Part (w i)) (d : ∀ i, Displayed (w i).x)
    (strict : ∀ i, (a i).q.dimension < (w i).j.dimension)

theorem replay (S : SmallTable.Solver) (hc : 2 ≤ c) (next : ∀ i, (a i).Next (c := c))
    (v : Visible (entries.encoding f) Γ (fun i => entries.ordinary (w i).j (w i).x))
    (masks : Word Γ (fun i => DomainWire.encode (d i)))
    (h : View Γ (fun i => (a i).q))
    (success : ∀ {β : Type} (g : β → α) (e : ∀ i, (a (g i)).q.individual),
      HandlesInstruction (entries.encoding f) (Γ.reindex g)
        (fun i => entries.ordinary (w (g i)).j (w (g i)).x) (fun i => next (g i) (e i))) :
    HandlesInstruction (entries.encoding f) Γ (fun i => entries.ordinary (w i).j (w i).x)
      (fun i => (a i).route (d i) (strict i) S hc (next i)) := by
  have t := Part.presented a v h
  apply branch (fun i => (a i).q.individual) t.individual
  · let g := @Subtype.val α fun i => (a i).q.individual
    apply Components.congr (success g (fun i => i.property))
    intro i
    rw [route,dite_eq_left i.property]
  · let g := @Subtype.val α fun i => ¬(a i).q.individual
    let b := fun i => a (g i)
    have u := (t.reindex g).bad (fun i => i.property)
    apply Components.congr (Part.handles b (fun i => d (g i)) (fun i => strict (g i))
      (fun i => (b i).q.bad i.property) (fun i => (b i).q.failed i.property)
      S hc (v.reindex g) (masks.reindex g) (h.reindex g) u)
    intro i
    rw [route,dite_eq_right i.property]

end
end Part
end GI.RAM.Auxiliary.SingleExponential.Components
