module

public import Isomorphism.SingleExponential.Chief.Mixed.Return
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Merge

@[expose] public section

/-!
# The actual weighted table as the starting point for the subset passes
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

open Formula Image GI.RAM.ShortRead
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.Tables.Subset Mixed.Cover GI.Position.Batches.Coupling

namespace Job

variable (j : Job)

def initial : Outer.Matrix j.x.a :=
  pad j.N.R.actual (· ∈ j.z.p.points)
    (fun i k => j.cells (GI.Tables.Subset.locate j.z.p i) (GI.Tables.Subset.locate j.z.p k))

theorem precise :
    (j.subset.run j.cells).run j.N.intersection =
      ((Outer.pulse j.x.a)^[Outer.rounds j.x.a] j.initial) ∅ ∅ :=
  Outer.replay (Outer.ρ j.x.a) (board j.x.a).d j.N.R.actual j.N.intersection _ j.initial

theorem both (P Q : Finset j.N.X) (hp : P ∈ j.z.p.points) (hq : Q ∈ j.z.p.points) :
    j.initial P Q = j.cells (GI.Tables.Subset.locate j.z.p ⟨P,hp⟩)
      (GI.Tables.Subset.locate j.z.p ⟨Q,hq⟩) := by
  simp only [initial,pad,dite_eq_left hp,dite_eq_left hq]

abbrev external (P Q : Finset j.N.X) := P ∉ j.z.p.points ∧ Q ∉ j.z.p.points

theorem neither (P Q : Finset j.N.X) (hn : j.external P Q) :
    j.initial P Q = whole j.N.R.actual := by
  simp only [initial,pad,dite_eq_right hn.1,ite_eq_right hn.2]

theorem one (P Q : Finset j.N.X) (h : ¬ (P ∈ j.z.p.points ∧ Q ∈ j.z.p.points))
    (hn : ¬ j.external P Q) : j.initial P Q = none := by
  unfold initial pad
  split
  · next hp => exact dite_eq_right (fun hq => h ⟨hp,hq⟩)
  next hp => exact ite_eq_left (by by_contra hq; exact hn ⟨hp,hq⟩)

end Job

structure Panel {α : Type} (Γ : Context α) (x : α → Job) : Prop where
  input : Outer.Input Γ (fun i => (x i).x.a)
  tracked : ∀ i, (x i).tracked

namespace Panel

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}
    (h : Panel Γ x)
    {I J : ∀ i, Finset (x i).N.X}
include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (r j) i = Γ.val j (e i)) :
    Panel Δ (x ∘ e) := ⟨h.input.pull e r he,fun i => h.tracked (e i)⟩

theorem reindex (e : β → α) : Panel (Γ.reindex e) (x ∘ e) :=
  h.pull e id (fun _ _ => rfl)

theorem rows : Cover.Roster Γ (fun i => board (x i).x.a) (fun i => (x i).z.p.points) :=
  Archive.Visible.congr h.input.masks.cover fun i =>
    congrArg (fun c => c.p.points) ((x i).cover_eq (h.tracked i))

theorem number (w : Shown Γ (fun i => board (x i).x.a) I)
    (hit : ∀ i, I i ∈ (x i).z.p.points) :
    Num Γ (fun i => (GI.Tables.Subset.locate (x i).z.p ⟨I i,hit i⟩).val) :=
  Outer.position h.rows w (fun i => (x i).z.p.distinct)
    (fun i => GI.Tables.Subset.locate (x i).z.p ⟨I i,hit i⟩)
    (fun i => GI.Tables.Subset.locate_at (x i).z.p ⟨I i,hit i⟩)

theorem outside (u : Shown Γ (fun i => board (x i).x.a) I)
    (v : Shown Γ (fun i => board (x i).x.a) J)
    (hn : ∀ i, ¬ (I i ∈ (x i).z.p.points ∧ J i ∈ (x i).z.p.points)) :
    Word Γ (fun i => Pullback.reply (x i).act ((x i).initial (I i) (J i))) := by
  have a := Outer.present h.rows u
  have b := Outer.present h.rows v
  have test : Num Γ (fun i => bit ((x i).external (I i) (J i))) :=
    bit_and (bit_not a) (bit_not b)
  apply cases_word test
  · apply (h.input.roots.reindex Subtype.val).congr
    intro i
    exact congrArg (Pullback.reply (x i.val).act) ((x i.val).neither _ _ i.property).symm
  apply (Word.bit _ false).congr
  intro i
  exact congrArg (Pullback.reply (x i.val).act) ((x i.val).one _ _ (hn i.val) i.property).symm

theorem padded (read : Readable Γ x) :
    Outer.Available Γ (fun i => (x i).x.a) (fun i => (x i).initial) := by
  intro β Δ e r he I J u v
  let b := x ∘ e
  have k : Panel Δ b := h.pull e r he
  let P := fun i => I i ∈ (b i).z.p.points ∧ J i ∈ (b i).z.p.points
  have test : Num Δ (fun i => bit (P i)) :=
    bit_and (Outer.present k.rows u) (Outer.present k.rows v)
  apply cases_word test
  · let z := @Subtype.val β P
    have h₁ := (k.reindex z).number (I := fun i => I (z i)) (u.reindex z)
      (fun i => i.property.1)
    have h₂ := (k.reindex z).number (I := fun i => J (z i)) (v.reindex z)
      (fun i => i.property.2)
    have got := read (Δ := Δ.reindex z) (e ∘ z) r (fun j i => he j (z i))
      (fun i => GI.Tables.Subset.locate (b (z i)).z.p ⟨I (z i),i.property.1⟩)
      (fun i => GI.Tables.Subset.locate (b (z i)).z.p ⟨J (z i),i.property.2⟩) h₁ h₂
    exact got.congr fun i => congrArg (Pullback.reply (b (z i)).act)
      ((b (z i)).both _ _ i.property.1 i.property.2).symm
  let z := @Subtype.val β (fun i => ¬ P i)
  exact (k.reindex z).outside (I := fun i => I (z i)) (J := fun i => J (z i))
    (u.reindex z) (v.reindex z) (fun i => i.property)

theorem merge : Merge Γ x := by
  intro read
  have done := h.input.final (h.padded read)
  have empty := Outer.Mask.empty (A := fun i => board (x i).x.a) h.input.masks.count
  exact Outer.Returned.congr (done.get empty empty) (fun i => (x i).precise.symm)

end Panel

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential
