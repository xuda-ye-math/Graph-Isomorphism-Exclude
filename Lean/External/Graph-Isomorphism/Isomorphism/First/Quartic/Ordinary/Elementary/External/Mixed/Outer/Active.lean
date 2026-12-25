module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Divide
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Find

@[expose] public section

/-!
# The singleton and larger arms of the point-table transition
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

abbrev results (a : α → Task) (c : ∀ i, Matrix (a i)) (k : α → ℕ)
    (I J : ∀ i, Axis (board (a i))) :=
  fun i => stage (a i) (c i) (k i+1) (I i) (J i)

theorem Returned.congr {x y : ∀ i, Cell (a i)} (v : Returned Γ a x)
    (e : ∀ i, x i = y i) : Returned Γ a y :=
  Word.congr v (fun i => congrArg (Pullback.reply (a i).act) (e i))

theorem branch {x : ∀ i, Cell (a i)} {P : α → Prop} (test : Num Γ (fun i => bit (P i)))
    (yes : Returned (Γ.reindex (@Subtype.val α P)) (a ∘ Subtype.val) (fun i => x i.val))
    (no : Returned (Γ.reindex (@Subtype.val α (fun i => ¬P i))) (a ∘ Subtype.val)
      (fun i => x i.val)) : Returned Γ a x := cases_word test yes no

namespace Input

variable (h : Input Γ a) (u : Shown Γ (board ∘ a) I) (v : Shown Γ (board ∘ a) J)
    (start : Available Γ a c)
    (old : Available Γ a (fun i => stage (a i) (c i) (k i)))
    (equal : ∀ i, (I i).card = (J i).card) (pos : ∀ i, (I i).card ≠ 0)

include h u v

include start equal pos in
theorem single (one : ∀ i, (I i).card = 1) :
    Returned Γ a (results a c k I J) := by
  let x := fun i => Domain.single (I i) (one i)
  let y := fun i => Domain.single (J i) ((equal i).symm.trans (one i))
  have first := h.pointResult (x := x) (y := y) (Mask.single u one)
    (Mask.single v (fun i => (equal i).symm.trans (one i)))
  have second := start.get u v
  apply Returned.congr (h.intersect first second)
  intro i
  rw [results,advance,dite_eq_left (equal i),ite_eq_right (pos i),dite_eq_left (one i)]
  have hi : {x i} = I i := (Domain.single_eq _ _).symm
  have hj : {y i} = J i := (Domain.single_eq _ _).symm
  exact congrArg (combine (a i) (point (ρ (a i)) (a i).N.R.actual (x i) (y i)))
    (congrArg₂ (c i) hi.symm hj.symm)

include old equal pos in
theorem bigger (ne : ∀ i, (I i).card ≠ 1) :
    Returned Γ a (results a c k I J) := by
  have large (i) : 2 ≤ (I i).card := by
    have := pos i
    have := ne i
    omega
  apply Returned.congr (h.divided old u v large)
  intro i
  rw [results,advance,dite_eq_left (equal i),ite_eq_right (pos i),dite_eq_right (ne i)]

include start old equal pos in
theorem positive : Returned Γ a (results a c k I J) := by
  let P := fun i => (I i).card = 1
  refine branch (P := P) (bit_eq_num (Shown.card u) (Num.const Γ 1)) ?_ ?_
  · let e := @Subtype.val α P
    exact (h.reindex e).single (k := k ∘ e) (I := fun j => I (e j)) (J := fun j => J (e j))
      (u.reindex e) (v.reindex e) (start.reindex e) (fun j => equal (e j))
      (fun j => pos (e j)) Subtype.property
  let e := @Subtype.val α (fun i => ¬ P i)
  exact (h.reindex e).bigger (k := k ∘ e) (c := fun j => c (e j))
    (I := fun j => I (e j)) (J := fun j => J (e j))
    (u.reindex e) (v.reindex e) (old.reindex e) (fun j => equal (e j))
    (fun j => pos (e j)) Subtype.property

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
