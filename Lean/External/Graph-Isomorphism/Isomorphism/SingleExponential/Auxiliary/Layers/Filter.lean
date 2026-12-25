module

public import Isomorphism.SingleExponential.Auxiliary.Layers.View
public import Isomorphism.SingleExponential.Auxiliary.Layers.Universal
public import Isomorphism.SingleExponential.Auxiliary.Components.Route

@[expose] public section

/-!
# A semisimple comparison inside one layer

First test the entire coset. If a single rectangle already excludes
some label, issue exactly its movement instruction and stop. Only
the remaining case needs simultaneous correction across rectangles.
The same procedure applies to later comparisons of smaller systems.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite

section

variable {w : Site} {c : ℕ} {P : Prop} (t : w.Prepared) (r : t.Ready)
    (a : Components.Part w) (d : Displayed w.x)
    (hs : a.q.dimension < w.j.dimension) (S : SmallTable.Solver) (hc : 2 ≤ c)

def mismatch (e : ¬ a.q.individual) : w.Task c :=
  ⟨(a.failure e).instruction d hs S hc,fun f _ h => (a.failure e).preserves d hs S hc f h⟩

abbrev Pending (c : ℕ) (P : Prop) :=
  a.q.goal ≠ Set.univ → a.q.individual → Trial (t.Decision r c) P

open scoped Classical in
def filter (ok : a.q.goal = Set.univ → P) (next : t.Pending r a c P) :
    Trial (t.Decision r c) P :=
  if e : a.q.goal = Set.univ then .pass (ok e)
  else if v : a.q.individual then next e v
  else .stop (.inl (mismatch a d hs S hc v))

theorem accept_filter (ok : a.q.goal = Set.univ → P) (next : t.Pending r a c P)
    (e : a.q.goal = Set.univ) : t.filter r a d hs S hc ok next = .pass (ok e) := by
  rw [filter,dite_eq_left e]

theorem continue_filter (ok : a.q.goal = Set.univ → P) (next : t.Pending r a c P)
    (e : a.q.goal ≠ Set.univ) (v : a.q.individual) :
    t.filter r a d hs S hc ok next = next e v := by
  rw [filter,dite_eq_right e,dite_eq_left v]

theorem reject_filter (ok : a.q.goal = Set.univ → P) (next : t.Pending r a c P)
    (e : a.q.goal ≠ Set.univ) (v : ¬ a.q.individual) :
    t.filter r a d hs S hc ok next = .stop (.inl (mismatch a d hs S hc v)) := by
  unfold filter
  exact (dite_eq_right e).trans (dite_eq_right v)

end

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}

variable (h : AtRecord f Γ w d t r) (a : ∀ i, Components.Part (w i))
    (hs : ∀ i, (a i).q.dimension < (w i).j.dimension)
    (S : SmallTable.Solver) (hc : 2 ≤ c)
    (view : Components.View Γ (fun i => (a i).q))
include h view

theorem AtRecord.mismatch (e : ∀ i, ¬ (a i).q.individual) :
    Handles f Γ w (fun i => mismatch (a i) (d i) (hs i) S hc (e i)) :=
  Components.Part.handles a d hs (fun i => (a i).q.bad (e i))
    (fun i => (a i).q.failed (e i)) S hc h.input.frame h.input.masks view
    ((Components.Part.presented a h.input.frame view).bad e)

theorem AtRecord.by_filter {P : α → Prop} (ok : ∀ i, (a i).q.goal = Set.univ → P i)
    (next : ∀ i, (t i).Pending (r i) (a i) c (P i))
    (rest : ∀ {β : Type} (g : β → α)
      (e : ∀ j, (a (g j)).q.goal ≠ Set.univ) (v : ∀ j, (a (g j)).q.individual),
      Report f (Γ.reindex g) (w ∘ g) (fun j => t (g j)) (fun j => r (g j))
        (P := fun j => P (g j)) (fun j => next (g j) (e j) (v j))) :
    Report f Γ w t r (P := P)
      (fun i => (t i).filter (r i) (a i) (d i) (hs i) S hc (ok i) (next i)) := by
  have q := Components.Part.presented a h.input.frame view
  apply Report.branch _ q.universal
  · exact Report.pass fun i => ⟨_,(t i.val).accept_filter _ _ _ _ _ _ _ _ i.property⟩
  let e := @Subtype.val α (fun i => ¬ (a i).q.goal = Set.univ)
  apply Report.branch _ (q.reindex e).individual
  · let g := @Subtype.val _ (fun i => (a (e i)).q.individual)
    have u := rest (e ∘ g) (fun i => i.val.property) (fun i => i.property)
    have eq i := (t (e (g i))).continue_filter (r (e (g i))) (a (e (g i))) (d (e (g i)))
      (hs (e (g i))) S hc (ok (e (g i))) (next (e (g i))) i.val.property i.property
    exact u.transfer (fun i => congrArg Layers.flag (eq i).symm)
      (fun i _ h => (eq i).symm.trans h)
  · let g := @Subtype.val _ (fun i => ¬ (a (e i)).q.individual)
    let z := e ∘ g
    have b := h.reindex z
    refine Report.task b.packet _
      (fun i => (t (z i)).reject_filter (r (z i)) (a (z i)) (d (z i)) (hs (z i))
        S hc (ok (z i)) (next (z i)) i.val.property i.property) ?_
    exact AtRecord.mismatch b (fun i => a (z i)) (fun i => hs (z i))
      S hc (view.reindex z) (fun i => i.property)

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
