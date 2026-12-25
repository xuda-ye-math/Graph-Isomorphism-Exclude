module

public import Isomorphism.SingleExponential.Auxiliary.History.Attempt

@[expose] public section

/-!
# Physical restoration of a balanced history

The rank bound fixes the number of rounds in advance. The final
test is repeated precisely on frozen records. In the other case
the retained record is the balanced result itself.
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

namespace Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {t : ∀ i, (w i).Prepared} (h : Visible Γ w t)
include h

theorem orbit (x : ∀ i, (t i).equation.Current)
    (hx : Word Γ (fun i => (t i).saved (x i))) :
    Word Γ (fun i => (t i).wire ((t i).equation.last (x i))) := by
  let r := fun i k => (t i).equation.move^[k] (false,x i)
  let v := fun i k => (t i).wire (r i k)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have init : Word Γ (fun i => v i 0) := (Word.bit _ false).append hx
  have cur : Word Δ (fun z => v z.1 z.2) := Word.input Δ none
  have tick : Word Δ (fun z => v z.1 (z.2+1)) :=
    ((h.weaken inc).move (fun z => r z.1 z.2) cur).congr fun z => by
      unfold v r
      rw [Function.iterate_succ_apply']
  exact Word.iterate (v := v) init h.rank tick (h.capacity.add (Num.const _ 1))
    (fun _ _ _ => wire_size _ _)

theorem by_final (x : ∀ i, (t i).equation.Current)
    (hx : Word Γ (fun i => (t i).saved (x i))) {out : α → Bits}
    (miss : ∀ {β : Type} (e : β → α) (b : ∀ j, (t (e j)).Bad),
      (∀ j, (t (e j)).equation.final ((t (e j)).equation.last (x (e j))) = .inl (b j)) →
      Probe.Ready (Γ.reindex e) (fun j => w (e j)) (fun j => (t (e j)).ask (b j)) →
      Word (Γ.reindex e) (fun j => out (e j)))
    (hit : ∀ {β : Type} (e : β → α) (y : ∀ j, (t (e j)).equation.Current),
      (∀ j, (t (e j)).equation.final ((t (e j)).equation.last (x (e j))) = .inr (y j)) →
      Word (Γ.reindex e) (fun j => (t (e j)).saved (y j)) →
      Word (Γ.reindex e) (fun j => out (e j))) : Word Γ out := by
  let s := fun i => (t i).equation.last (x i)
  obtain ⟨flag,body⟩ := decode (w := w) (t := t) s (h.orbit x hx)
  apply cases_word flag
  · let f := @Subtype.val α (fun i => (s i).1 = true)
    have eq (j) : (t (f j)).equation.final (s (f j)) =
        (t (f j)).equation.attempt (s (f j)).2 := ite_eq_left j.property
    apply (h.reindex f).by_attempt (fun i => (s (f i)).2) (body.reindex f)
    · intro β e b hb
      exact miss (f ∘ e) b (fun j => (eq (e j)).trans (hb j))
    intro β e y hy
    exact hit (f ∘ e) y (fun j => (eq (e j)).trans (hy j))
  let f := @Subtype.val α (fun i => (s i).1 ≠ true)
  exact hit f (fun j => (s (f j)).2) (fun j => ite_eq_right j.property) (body.reindex f)

theorem by_restore (x : ∀ i, (t i).equation.Current)
    (hx : Word Γ (fun i => (t i).saved (x i))) {out : α → Bits}
    (miss : ∀ {β : Type} (e : β → α) (b : ∀ j, (t (e j)).Bad),
      (∀ j, (t (e j)).equation.restore (x (e j)) = .inl (b j)) →
      Probe.Ready (Γ.reindex e) (fun j => w (e j)) (fun j => (t (e j)).ask (b j)) →
      Word (Γ.reindex e) (fun j => out (e j)))
    (hit : ∀ {β : Type} (e : β → α)
      (y : ∀ j, {z : (t (e j)).equation.Ready // z.1 ≤ (x (e j)).1}),
      (∀ j, (t (e j)).equation.restore (x (e j)) = .inr (y j)) →
      Word (Γ.reindex e) (fun j => (t (e j)).saved (GI.Auxiliary.SingleExponential.History.dropBound (y j))) →
      Word (Γ.reindex e) (fun j => out (e j))) : Word Γ out := by
  apply h.by_final x hx
  · intro β e b hb
    exact miss e b (fun j => (t (e j)).equation.restore_bad _ _ (hb j))
  intro β e y he hy
  choose a ha hb using fun j => (t (e j)).equation.restore_good _ _ (he j)
  exact hit e a ha (hy.congr fun j => congrArg (t (e j)).saved (hb j).symm)

end Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
