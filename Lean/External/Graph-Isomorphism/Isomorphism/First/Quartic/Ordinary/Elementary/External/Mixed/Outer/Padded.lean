module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Kernel

@[expose] public section

/-!
# Reading the cache after descent to the listed rows
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset

open Formula Image Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay (receipts wrap)
open GI.RAM.ShortRead GI.Position.Batches
open Mixed.Local (Task)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

theorem in_lists (x : Task) (P Q : Axis (board x))
    (hp : P ∈ x.C.p.points) (hq : Q ∈ x.C.p.points) :
    initial x P Q = x.cells (GI.Tables.Subset.locate x.C.p ⟨P,hp⟩)
      (GI.Tables.Subset.locate x.C.p ⟨Q,hq⟩) := by
  simp only [initial,pad,dite_eq_left hp,dite_eq_left hq]

abbrev external (x : Task) (P Q : Axis (board x)) :=
  P ∉ x.C.p.points ∧ Q ∉ x.C.p.points

theorem in_neither (x : Task) (P Q : Axis (board x)) (hn : external x P Q) :
    initial x P Q = whole x.N.R.actual := by
  simp only [initial,pad,dite_eq_right hn.1,ite_eq_right hn.2]

theorem mixed (x : Task) (P Q : Axis (board x))
    (h : ¬ (P ∈ x.C.p.points ∧ Q ∈ x.C.p.points)) (hn : ¬ external x P Q) :
    initial x P Q = none := by
  unfold initial pad
  split
  · next hp => exact dite_eq_right (fun hq => h ⟨hp,hq⟩)
  next hp => exact ite_eq_left (by by_contra hq; exact hn ⟨hp,hq⟩)

namespace Input

variable {I J : ∀ i, Axis (board (a i))}

variable (h : Input Γ a)
include h

theorem rowNumber (w : Shown Γ (board ∘ a) I) (hit : ∀ i, I i ∈ (a i).C.p.points) :
    Num Γ (fun i => (GI.Tables.Subset.locate (a i).C.p ⟨I i,hit i⟩).val) :=
  position h.masks.cover w (fun i => (a i).C.p.distinct)
    (fun i => GI.Tables.Subset.locate (a i).C.p ⟨I i,hit i⟩)
    (fun i => GI.Tables.Subset.locate_at (a i).C.p ⟨I i,hit i⟩)

theorem outside (u : Shown Γ (board ∘ a) I) (v : Shown Γ (board ∘ a) J)
    (hn : ∀ i, ¬ (I i ∈ (a i).C.p.points ∧ J i ∈ (a i).C.p.points)) :
    Returned Γ a (fun i => initial (a i) (I i) (J i)) := by
  have test : Num Γ (fun i => bit (external (a i) (I i) (J i))) :=
    bit_and (bit_not (present h.masks.cover u)) (bit_not (present h.masks.cover v))
  apply cases_word test
  · apply (h.roots.reindex Subtype.val).congr
    intro i
    exact congrArg (Pullback.reply (a i.val).act) (in_neither _ _ _ i.property).symm
  apply (Word.bit _ false).congr
  intro i
  exact congrArg (Pullback.reply (a i.val).act) (mixed _ _ _ (hn i.val) i.property).symm

theorem padded (read : Local.Readable Γ a) : Available Γ a (fun i => initial (a i)) := by
  intro β Δ e r he I J u v
  let b := a ∘ e
  have k : Input Δ b := h.pull e r he
  let P := fun i => I i ∈ (b i).C.p.points ∧ J i ∈ (b i).C.p.points
  have test : Num Δ (fun i => bit (P i)) :=
    bit_and (present k.masks.cover u) (present k.masks.cover v)
  apply cases_word test
  · let z := @Subtype.val β P
    have h₁ := (k.reindex z).rowNumber (I := fun i => I (z i)) (u.reindex z)
      (fun i => i.property.1)
    have h₂ := (k.reindex z).rowNumber (I := fun i => J (z i)) (v.reindex z)
      (fun i => i.property.2)
    have got := read (Δ := Δ.reindex z) (e ∘ z) r (fun j i => he j (z i))
      (fun i => GI.Tables.Subset.locate (b (z i)).C.p ⟨I (z i),i.property.1⟩)
      (fun i => GI.Tables.Subset.locate (b (z i)).C.p ⟨J (z i),i.property.2⟩) h₁ h₂
    exact got.congr fun i => congrArg (Pullback.reply (b (z i)).act)
      (in_lists _ _ _ i.property.1 i.property.2).symm
  let z := @Subtype.val β (fun i => ¬ P i)
  exact (k.reindex z).outside (I := fun i => I (z i)) (J := fun i => J (z i))
    (u.reindex z) (v.reindex z) (fun i => i.property)

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
