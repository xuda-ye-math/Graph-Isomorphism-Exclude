module

public import GIReduce.Auxiliary.SingleExponential.Forest.Inspect
public import Isomorphism.SingleExponential.Auxiliary.Forest.Bisect
public import Isomorphism.SingleExponential.Auxiliary.Forest.Narrow
public import Isomorphism.SingleExponential.Auxiliary.Forest.Output
public import Isomorphism.SingleExponential.Auxiliary.Forest.Tables
public import Isomorphism.SingleExponential.Auxiliary.Replay.Partition

@[expose] public section

/-!
# Executing the forest inspector

Each paid branch passes a subgroup test and the next tree to the
Schreier procedure. A finished branch emits the ordered masks. The
construction is independent of the other data in the comparison.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open First.Quartic.LabelScheme TreeWire
open scoped Classical

variable {α : Type} {Γ : Context α} {q : α → Instance}
    {x : ∀ i, Frame Forest.history (q i)}

def Runs (Γ : Context α) {q : α → Instance} (x : ∀ i, Frame Forest.history (q i))
    (r : ∀ i, Forest.Outcome (x i)) : Prop :=
  ∀ f : ∀ i, Split (x i) → Bits,
    (∀ {β : Type} (e : β → α) (b : ∀ i, Split (x (e i))),
      Physical (Γ.reindex e) (fun i => x (e i)) b →
      Word (Γ.reindex e) (fun i => f (e i) (b i))) →
    Word Γ (fun i => (r i).elim (f i) (fun a => Codec.nat.put 1 ++ DomainWire.encode a))

namespace Runs

theorem left {b : ∀ i, Split (x i)} (h : Physical Γ x b) :
    Runs Γ x (fun i => .inl (b i)) := fun _ k => k id b h

theorem right {a : ∀ i, Forest.Displayed (x i)} (h : Word Γ (fun i => DomainWire.encode (a i))) :
    Runs Γ x (fun i => .inr (a i)) := fun _ _ => Replay.tag 1 h

theorem branch {p : α → Prop} [∀ i, Decidable (p i)]
    {a : ∀ i, p i → Forest.Outcome (x i)} {b : ∀ i, ¬p i → Forest.Outcome (x i)}
    (h : Num Γ (fun i => bit (p i)))
    (yes : Runs (Γ.reindex (@Subtype.val α p)) (fun i => x i.val)
      (fun i => a i.val i.property))
    (no : Runs (Γ.reindex (@Subtype.val α (fun i => ¬p i))) (fun i => x i.val)
      (fun i => b i.val i.property)) :
    Runs Γ x (fun i => if hi : p i then a i hi else b i hi) := by
  intro f k
  refine cases_word h ?_ ?_
  · apply (yes (fun i => f i.val) (fun e l t => k (Subtype.val ∘ e) l t)).congr
    intro i
    simp only [dite_eq_left i.property]
  apply (no (fun i => f i.val) (fun e l t => k (Subtype.val ∘ e) l t)).congr
  intro i
  simp only [dite_eq_right i.property]

end Runs

namespace Input

variable (v : Input Γ x) (R : ∀ i, Forest.Crown (x i)) (hn : ∀ i, Forest.group (x i) ≠ ⊥)
include v

theorem fibers (ht : ∀ i u, (R i).Thin u) (hs : ∀ i u, Forest.Small (R i) u) :
    Runs Γ x (fun i => Forest.Inspect.fibers (R i) (hn i) (ht i) (hs i)) := by
  have h := v.narrowFailures R ht
  unfold Forest.Inspect.fibers
  refine Runs.branch (nonempty h) ?_ ?_
  · exact Runs.left ((v.reindex Subtype.val).narrow (fun i => R i.val) _
      (head (Archive.Visible.reindex h Subtype.val) (fun i => i.property))
      (fun i => ht i.val) (fun i => Forest.failed _ _ i.property))
  exact Runs.right ((v.reindex Subtype.val).result _ _)

theorem inspectAreas (ht : ∀ i u, (R i).Thin u) :
    Runs Γ x (fun i => Forest.Inspect.areas (R i) (hn i) (ht i)) := by
  have h := v.sizeFailures R
  unfold Forest.Inspect.areas
  refine Runs.branch (nonempty h) ?_ ?_
  · exact Runs.left ((v.reindex Subtype.val).bisect (fun i => R i.val) _
      (head (Archive.Visible.reindex h Subtype.val) (fun i => i.property))
      (fun i => Forest.failed _ _ i.property))
  exact (v.reindex Subtype.val).fibers _ _ _ _

theorem widths : Runs Γ x (fun i => Forest.Inspect.widths (R i) (hn i)) := by
  have h := v.widthFailures R
  unfold Forest.Inspect.widths
  refine Runs.branch (nonempty h) ?_ ?_
  · exact Runs.left ((v.reindex Subtype.val).broad (fun i => R i.val) _
      (head (Archive.Visible.reindex h Subtype.val) (fun i => i.property))
      (fun i => Forest.failed _ _ i.property))
  exact (v.reindex Subtype.val).inspectAreas _ _ _

theorem localActions (hp : ∀ i, Forest.Local.Prim (x i)) :
    Runs Γ x (fun i => Forest.Inspect.localActions (x i) (hp i)) := by
  unfold Forest.Inspect.localActions
  refine Runs.branch v.trivial (Runs.right (Num.const _ 0).put) ?_
  have w := v.reindex (@Subtype.val α (fun i => Forest.group (x i) ≠ ⊥))
  have h := w.faults
  refine Runs.branch (nonempty h) ?_ ?_
  · exact Runs.left ((w.reindex Subtype.val).cut _
      (head (Archive.Visible.reindex h Subtype.val) (fun i => i.property))
      (fun i => hp i.val.val) (fun i => Forest.Local.first _ i.property))
  exact (w.reindex Subtype.val).widths _ _

theorem inspect : Runs Γ x (fun i => Forest.inspect (x i)) := by
  intro f k
  have r := v.refine.localActions (fun i => Forest.Local.refined (x i))
  have h := r (fun i b => f i (Forest.Inspect.restore (x i) b)) (fun e b t =>
    k e (fun i => Forest.Inspect.restore (x (e i)) (b i)) ⟨t.forest,t.mem⟩)
  apply h.congr
  intro i
  dsimp only [Forest.inspect]
  cases Forest.Inspect.localActions (Forest.Refine.frame (x i)) (Forest.Local.refined (x i)) with
  | inl => rfl
  | inr a => cases a <;> rfl

end Input

universe u v

theorem inspector {P : Type u} {read : P → Instance} {c : ℕ}
    (D : Contract.{u,v} Forest.history read c) (E : Encoding D)
    (lift : ∀ x, Forest.Displayed x.frame → D.Normal x)
    (hforest : ∀ p t, E.forest p t = TreeWire.encode (read p) t)
    (hnormal : ∀ x a, E.normal x (lift x a) = DomainWire.encode a)
    (hinspect : ∀ x, D.inspect x = (Forest.inspect x.frame).map id (lift x)) :
    Inspector E := by
  intro α Γ z v
  have w : Input Γ (fun i => (z i).frame) :=
    ⟨v.degree,v.budget,v.forest.congr (fun _ => hforest _ _),v.generators⟩
  have h := w.inspect (fun i b => E.inspection (z i) (.inl b)) (fun e b t =>
    partition (v.reindex e) b t.mem (t.forest.congr (fun _ => (hforest _ _).symm)))
  apply h.congr
  intro i
  dsimp only
  rw [hinspect]
  cases Forest.inspect (z i).frame with
  | inl => rfl
  | inr a => exact congrArg (Codec.nat.put 1 ++ ·) (hnormal _ a).symm

end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM
