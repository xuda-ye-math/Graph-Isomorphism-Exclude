module

public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Interface
public import GIMachine.Quartic.Aligned.Common.Fields
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# A single pending question or a fully restored reply

A framed reply always occupies at least one bit. Therefore an empty
word signals a pending question. On a completed call the first frame
is consumed and the rest is preserved verbatim.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Elementary GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Image GI.RAM.Quartic.Aligned.Common

section

variable {k : ℕ} (x : Input) (f : Answers x k) (r : Job x k)
    (pre rem : List (Job x k)) (tail out : Bits)

theorem split_one (l : pre ++ rem = [r]) (stop : rem ≠ [] → tail = []) :
    let w := tape x f pre ++ tail
    let y := event (Driver.frame out ++ tail) (questions x rem)
    let a := Jobs.affinePacket x.m r
    (w = [] ∧ y = true :: a.input) ∨
      (w = Driver.frame (a.reply (f r)) ++ tail ∧ y = false :: (Driver.frame out ++ tail)) := by
  cases pre with
  | nil =>
    change rem = [r] at l
    subst rem
    rw [stop (List.cons_ne_nil _ _)]
    exact Or.inl ⟨rfl,rfl⟩
  | cons q pre =>
    rw [List.cons_append] at l
    obtain ⟨rfl,h⟩ := List.cons.inj l
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h
    right
    exact ⟨by simp only [tape,List.flatMap_cons,List.flatMap_nil,List.append_nil],rfl⟩

theorem frame_ne (w u : Bits) : Driver.frame w ++ u ≠ [] := by
  intro he
  have h := congrArg List.length he
  rw [List.length_append,Driver.frame_length,List.length_nil] at h
  omega

end

section

variable {α : Type} {Γ : Formula.Context α} {k : ℕ}
    (x : α → Input) (f : ∀ i, Answers (x i) k)
    (pre rem : ∀ i, List (Job (x i) k)) (tail out : α → Bits)
    (hw : Word Γ (fun i => tape (x i) (f i) (pre i) ++ tail i))

include hw

theorem completed (l : ∀ i, pre i ++ rem i = []) (ho : Word Γ out) :
    Word Γ (fun i => event (Driver.frame (out i) ++ tail i) (questions (x i) (rem i))) := by
  apply ((Word.const Γ [false]).append ((Fields.frame_word ho).append hw)).congr
  intro i
  obtain ⟨h₁,h₂⟩ := List.append_eq_nil_iff.mp (l i)
  rw [h₁,h₂]
  rfl

theorem consume (r : ∀ i, Job (x i) k)
    (l : ∀ i, pre i ++ rem i = [r i]) (stop : ∀ i, rem i ≠ [] → tail i = [])
    (ask : Word Γ (fun i => (Jobs.affinePacket (x i).m (r i)).input))
    (restore : ∀ {β : Type} (e : β → α),
      Word (Γ.reindex e) (fun z =>
        (Jobs.affinePacket (x (e z)).m (r (e z))).reply (f (e z) (r (e z)))) →
      Word (Γ.reindex e) (fun z => out (e z))) :
    Word Γ (fun i => event (Driver.frame (out i) ++ tail i) (questions (x i) (rem i))) := by
  let w := fun i => tape (x i) (f i) (pre i) ++ tail i
  let P := fun i => w i = []
  have hs (i : α) := split_one (x i) (f i) (r i) (pre i) (rem i) (tail i) (out i) (l i) (stop i)
  have ht : Num Γ (fun i => bit (P i)) :=
    (bit_isZero hw.length).congr fun _ => by simp only [P,w,List.length_eq_zero_iff]
  apply cases_word ht
  · apply ((Word.const _ [true]).append (ask.reindex (@Subtype.val α P))).congr
    intro z
    rcases hs z.val with h | h
    · exact h.2.symm
    · exact (frame_ne _ _ (h.1.symm.trans z.property)).elim
  · let e := @Subtype.val α fun i => ¬ P i
    have he (z : {i // ¬ P i}) := (hs (e z)).resolve_left (fun h => z.property h.1)
    have data := (hw.reindex e).congr (fun z => (he z).1)
    obtain ⟨a,t⟩ := Fields.split data
    apply ((Word.const _ [false]).append ((Fields.frame_word (restore e a)).append t)).congr
    exact fun z => (he z).2.symm

end

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route
