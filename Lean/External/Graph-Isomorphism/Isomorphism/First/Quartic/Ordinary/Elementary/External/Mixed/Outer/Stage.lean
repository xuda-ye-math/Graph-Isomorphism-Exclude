module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Active

@[expose] public section

/-!
# Equal sizes, empty rows and the complete bisection step
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset

open Formula Image Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay (receipts wrap)
open GI.RAM.ShortRead GI.Position.Batches
open Mixed.Local (Task)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.LabelScheme GI.Position.Equalizer

variable {c r : ∀ i, Matrix (a i)} {I J : ∀ i, Axis (board (a i))}
variable {k : α → ℕ}

namespace Input

variable (h : Input Γ a) (u : Shown Γ (board ∘ a) I) (v : Shown Γ (board ∘ a) J)
    (start : Available Γ a c)
    (old : Available Γ a (fun i => stage (a i) (c i) (k i)))
    (equal : ∀ i, (I i).card = (J i).card) (pos : ∀ i, (I i).card ≠ 0)

include h u v

include start old equal in
theorem balanced : Returned Γ a (results a c k I J) := by
  let P := fun i => (I i).card = 0
  refine branch (P := P) (bit_isZero (Shown.card u)) ?_ ?_
  · let e := @Subtype.val α P
    apply Returned.congr (h.reindex e).roots
    intro j
    rw [results,advance,dite_eq_left (equal j.val),ite_eq_left j.property]
    rfl
  let e := @Subtype.val α (fun i => ¬ P i)
  exact (h.reindex e).positive (k := k ∘ e) (I := fun j => I (e j)) (J := fun j => J (e j))
    (u.reindex e) (v.reindex e) (start.reindex e) (old.reindex e)
    (fun j => equal (e j)) Subtype.property

include start old in
theorem rowStep : Returned Γ a (results a c k I J) := by
  let P := fun i => (I i).card = (J i).card
  refine branch (P := P) (bit_eq_num (Shown.card u) (Shown.card v)) ?_ ?_
  · let e := @Subtype.val α P
    exact (h.reindex e).balanced (k := k ∘ e) (I := fun j => I (e j)) (J := fun j => J (e j))
      (u.reindex e) (v.reindex e) (start.reindex e) (old.reindex e) Subtype.property
  let e := @Subtype.val α (fun i => ¬ P i)
  have no : Returned (Γ.reindex e) (a ∘ e) (fun _ => none) := Word.bit _ false
  apply Returned.congr no
  intro j
  rw [results,advance,dite_eq_right j.property]

include start old in
omit u v in
theorem step : Available Γ a (fun i => stage (a i) (c i) (k i+1)) := by
  intro β Δ e r he I J u v
  exact (h.pull (Δ := Δ) e r he).rowStep (k := k ∘ e) (I := I) (J := J)
    u v (start.pull e r he) (old.pull e r he)

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
