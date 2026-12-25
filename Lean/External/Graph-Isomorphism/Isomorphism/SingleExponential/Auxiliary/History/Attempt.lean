module

public import Isomorphism.SingleExponential.Auxiliary.History.Step
public import Isomorphism.SingleExponential.Auxiliary.History.Advance

@[expose] public section

/-!
# Fixed storage for restoring balanced histories

A single flag marks a failed record. While that flag is set the
record is retained, allowing the final reader to reconstruct the
same question even for failures early in the pass.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open GI.Auxiliary.Common GI.Auxiliary.Common.Regular
attribute [local instance] GI.Auxiliary.Projection.Common.finite

section

variable {w : Site} (t : w.Prepared)

abbrev saved (x : t.equation.Current) := t.store x.2

def wire (s : t.equation.State) := [s.1] ++ t.saved s.2

theorem wire_size (s : t.equation.State) : (t.wire s).length ≤ t.capacity + 1 :=
  Nat.succ_le_succ (t.store_size s.2.2)

end

namespace Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {t : ∀ i, (w i).Prepared} (h : Visible Γ w t)
include h

theorem by_attempt (x : ∀ i, (t i).equation.Current)
    (hx : Word Γ (fun i => (t i).saved (x i))) {out : α → Bits}
    (miss : ∀ {β : Type} (e : β → α) (b : ∀ j, (t (e j)).Bad),
      (∀ j, (t (e j)).equation.attempt (x (e j)) = .inl (b j)) →
      Probe.Ready (Γ.reindex e) (fun j => w (e j)) (fun j => (t (e j)).ask (b j)) →
      Word (Γ.reindex e) (fun j => out (e j)))
    (hit : ∀ {β : Type} (e : β → α) (y : ∀ j, (t (e j)).equation.Current),
      (∀ j, (t (e j)).equation.attempt (x (e j)) = .inr (y j)) →
      Word (Γ.reindex e) (fun j => (t (e j)).saved (y j)) →
      Word (Γ.reindex e) (fun j => out (e j))) : Word Γ out := by
  have a := Stored.read (w := w) (t := t) (u := fun i => (x i).2) hx
  apply (a.cut h).by_solve
  · intro β e b he
    exact miss e b (fun j => (t (e j)).equation.miss (x (e j)) (b j) (he j))
  intro β e v he u
  exact hit e (fun j => ⟨_,(x (e j)).2.combine (v j).1 (v j).2⟩)
    (fun j => (t (e j)).equation.hit (x (e j)) (v j) (he j))
    ((a.reindex e).combine (h.reindex e) v u).word

omit h in
private theorem flagged {b : α → Bool} {l : α → Bits}
    (hs : Word Γ (fun i => [b i] ++ l i)) :
    Num Γ (fun i => bit (b i = true)) ∧ Word Γ l := by
  refine ⟨?_,(hs.drop (Num.const _ 1)).congr fun _ => rfl⟩
  apply (hs.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
  intro i
  cases b i <;> simp [bit]

omit h in
theorem decode (s : ∀ i, (t i).equation.State)
    (hs : Word Γ (fun i => (t i).wire (s i))) :
    Num Γ (fun i => bit ((s i).1 = true)) ∧ Word Γ (fun i => (t i).saved (s i).2) :=
  flagged (b := fun i => (s i).1) (l := fun i => (t i).saved (s i).2) hs

theorem move (s : ∀ i, (t i).equation.State)
    (hs : Word Γ (fun i => (t i).wire (s i))) :
    Word Γ (fun i => (t i).wire ((t i).equation.move (s i))) := by
  obtain ⟨bit,body⟩ := decode (w := w) (t := t) s hs
  apply cases_word bit
  · let f := @Subtype.val α (fun i => (s i).1 = true)
    exact (hs.reindex f).congr fun j => congrArg (t (f j)).wire
      ((t (f j)).equation.freeze (s (f j)) j.property).symm
  let f := @Subtype.val α (fun i => (s i).1 ≠ true)
  apply (h.reindex f).by_attempt (fun j => (s (f j)).2) (body.reindex f)
  · intro β e b he _
    apply ((Word.bit _ true).append (body.reindex (f ∘ e))).congr
    intro j
    exact congrArg (t (f (e j))).wire ((t (f (e j))).equation.stop _ (e j).property _ (he j)).symm
  intro β e y he hy
  apply ((Word.bit _ false).append hy).congr
  intro j
  exact congrArg (t (f (e j))).wire ((t (f (e j))).equation.next _ (e j).property _ (he j)).symm

end Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
