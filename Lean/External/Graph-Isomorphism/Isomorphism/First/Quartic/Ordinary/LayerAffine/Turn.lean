module

public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Advance
public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Step

@[expose] public section

/-!
# One backward pass through a located section

An idle section consumes nothing. At a strict section the parameter
frame and its top labels stay fixed, while the two visible slices
select the affine call and its restoration.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Cursor

open GI.RAM GI.RAM.Formula GI.RAM.First.Image GI.RAM.Quartic.Aligned.Common
open GI.Faithful GI.Faithful.Layer GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary

variable {k b : ℕ}

section

variable {x : Input} (q : Cursor x) (A : Solver k) (ha : Priced A b) (z : x.sample.t.Pairs)

theorem skip (h : q.ended) : send A ha q z = .done z := by
  rcases q with ⟨B,hb,p⟩
  cases p with
  | done => rfl
  | next w => exact (w.strict.not_ge (w.small.trans h)).elim

theorem inside : q.B.group ≤ x.F.kernel :=
  (Series.ascending (j := x.j) (hd := x.hd) q.series).trans x.F.leftover_inside

theorem vector (h : ¬q.ended) : q.B.VectorLayer q.next.B := by
  rcases q with ⟨B,hb,p⟩
  cases p with
  | done he => exact (h he.ge).elim
  | next w v => exact v

def active (h : ¬q.ended) : Section :=
  { x := x, B := q.B, U := q.next.B, vector := q.vector h,
    above := q.above, inside := q.next.inside }

theorem use (h : ¬q.ended) : (q.active h).send A ha z = send A ha q z := by
  rcases q with ⟨B,hb,p⟩
  cases p with
  | done he => exact (h he.ge).elim
  | next => rfl

end

variable {α : Type} {Γ : Formula.Context α} {x : α → Input} {A : Solver k} {ha : Priced A b}

theorem turn (build : Build A ha) (q : ∀ i, Cursor (x i))
    (y : ∀ i, (x i).sample.t.Pairs) (f : ∀ i, Answers (x i) k)
    (pre rem : ∀ i, List (Job (x i) k)) (tail : α → Bits)
    (src : Source Γ x)
    (lower : Word Γ (fun i => (q i).B.generatorBits))
    (upper : Word Γ (fun i => (x i).F.leftover.generatorBits))
    (built : ∀ i, (q i).Built)
    (hy : Word Γ (fun i => (x i).sample.pairs (y i)))
    (hv : ∀ i, (x i).sample.t.Valid (q i).next.B (y i))
    (hf : ∀ i, Good (x i) (f i) ((send A ha (q i) (y i)).requests (f i)))
    (split : ∀ i, pre i ++ rem i = (send A ha (q i) (y i)).requests (f i))
    (rest : ∀ i, rem i ≠ [] → tail i = [])
    (ht : Word Γ (fun i => tape (x i) (f i) (pre i) ++ tail i)) :
    Word Γ (fun i => event
      (Driver.frame ((x i).sample.pairs ((send A ha (q i) (y i)).run (f i))) ++ tail i)
      (questions (x i) (rem i))) := by
  apply cases_word (P := fun i => (q i).ended) (test q src.engine lower upper)
  · let e := @Subtype.val α (fun i => (q i).ended)
    apply (Word.reindex ((Word.bit _ false).append ((Fields.frame_word hy).append ht)) e).congr
    intro i
    have h := split i.val
    rw [(q i.val).skip A ha _ i.property] at h ⊢
    change pre i.val ++ rem i.val = [] at h
    obtain ⟨hp,hr⟩ := List.append_eq_nil_iff.mp h
    change [false] ++ (Driver.frame _ ++ (tape _ _ (pre i.val) ++ tail i.val)) = _
    rw [hp,hr]
    rfl
  · let e := @Subtype.val α (fun i => ¬(q i).ended)
    let r := fun i => (q (e i)).active i.property
    have he (i) : (r i).send A ha (y (e i)) = send A ha (q (e i)) (y (e i)) :=
      (q (e i)).use A ha _ i.property
    have found := advance q src.engine lower upper built
    have h := Section.replay build r (fun i => y (e i)) (fun i => f (e i))
      (fun i => pre (e i)) (fun i => rem (e i)) (tail ∘ e)
      (src.reindex e) (lower.reindex e) (found.reindex e) (hy.reindex e)
      (fun i => hv (e i)) (fun i => by rw [he]; exact hf _)
      (fun i => by rw [he]; exact split _) (fun i => rest (e i)) (ht.reindex e)
    apply h.congr
    intro i
    rw [he]
    rfl

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Cursor
