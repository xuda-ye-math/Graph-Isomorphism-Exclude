module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Physical
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Root
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.Contract

@[expose] public section

/-!
# Routing the last record of a synchronization scan

A small root receives its direct comparison first. At a large level
a successful terminal test supplies a common correction, and a failed
test passes both sets of rows to the movement table.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Part

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open Double.Site Double.Site.Prepared
open GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree

variable {c : ℕ} (k : SmallFailed c largeLevelC) (m : ThinFailed c)

open scoped Classical in
def atExit {w : Site} (d : Displayed w.x) (a : Part w) (h : a.Bounds)
    {r : Hand} (A : a.q.DemandAt r) (lin : A.Linear)
    (b : Tree.SquarePaid A (Fintype.card w.j.X) (allowance w)) (hs : 1 ≤ Fintype.card w.j.X)
    (z : Cursor a.q A hs) (halt : ¬ z.Live) : Reduction.Result a c :=
  if t : z.Small then
    a.smallRoot k d h A lin b.local_cost (z.smallRoot t)
  else if u : z.Passes then
    a.success (z.lifted u) (z.successful halt u)
  else m d a h A lin b hs (z.failure t u)

variable {α : Type} {Γ : Context α} {w : α → Site} {f : entries.Steps c}
    {d : ∀ i, Displayed (w i).x} {a : ∀ i, Part (w i)}
    (hk : k.Renders) (hm : m.Renders)
    (v : Input f Γ w d) (h : ∀ i, (a i).Bounds)

include hk hm v in
theorem atExit_renders {r : Hand} (A : ∀ i, (a i).q.DemandAt r)
    (lin : ∀ i, (A i).Linear)
    (b : ∀ i, Tree.SquarePaid (A i) (Fintype.card (w i).j.X) (allowance (w i)))
    (hs : ∀ i, 1 ≤ Fintype.card (w i).j.X)
    (z : ∀ i, Cursor (a i).q (A i) (hs i)) (halt : ∀ i, ¬ (z i).Live)
    (u : Listed Γ (fun i => (a i).q) r A) (l : Cursor.Read z Γ)
    (t : Cursor.Tested Γ z) :
    Reduction.Delivered f Γ w a
      (fun i => (a i).atExit k m (d i) (h i) (A i) (lin i) (b i) (hs i) (z i) (halt i)) := by
  let P := fun i => (z i).Small
  have budget : Num Γ (fun i => 2 ^ Fintype.card (w i).j.X) := v.frame.budget
  apply Reduction.Delivered.branch P (l.small u budget)
  · let e := @Subtype.val α P
    have le := l.weaken (e := e) (Δ := Γ.reindex e) ⟨id, fun _ _ => rfl⟩
    apply (smallRooted k hk (a := fun i => a (e i)) (v.reindex e)
      (fun i => h (e i)) (fun i => A (e i)) (fun i => lin (e i))
      (fun i => (b (e i)).local_cost) (fun i => (z (e i)).smallRoot i.property)
      (u.reindex e) le.parents le.rows le.proj).congr
    intro i
    rw [atExit, dite_eq_left i.property]
  · let e := @Subtype.val α fun i => ¬ P i
    let Q := fun i : Subtype (fun i => ¬ P i) => (z (e i)).Passes
    apply Reduction.Delivered.branch Q ((l.passes t).reindex e)
    · let g := e ∘ @Subtype.val _ Q
      have le := l.weaken (e := g) (Δ := Γ.reindex g) ⟨id, fun _ _ => rfl⟩
      have te := t.weaken (e := g) (Δ := Γ.reindex g) ⟨id, fun _ _ => rfl⟩
      apply (succeeded (f := f) (a := fun i => a (g i))
        (le.lifted te (fun i => i.property))
        (fun i => (z (g i)).successful (halt (g i)) i.property)).congr
      intro i
      rw [atExit, dite_eq_right i.val.property, dite_eq_left i.property]
      rfl
    · let g := e ∘ @Subtype.val _ (fun i => ¬ Q i)
      have le := l.weaken (e := g) (Δ := Γ.reindex g) ⟨id, fun _ _ => rfl⟩
      have te := t.weaken (e := g) (Δ := Γ.reindex g) ⟨id, fun _ _ => rfl⟩
      apply (hm (fun i => a (g i)) (fun i => h (g i)) (fun i => A (g i))
        (fun i => lin (g i)) (fun i => b (g i)) (fun i => hs (g i))
        (fun i => (z (g i)).failure i.val.property i.property)
        (v.reindex g) (u.reindex g) le.parents le.rows le.proj te).congr
      intro i
      rw [atExit, dite_eq_right i.val.property, dite_eq_right i.property]
      rfl

end GI.RAM.Auxiliary.SingleExponential.Components.Part
