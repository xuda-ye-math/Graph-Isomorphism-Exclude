module

public import GIMachine.First.Restrict.Select

@[expose] public section

/-!
# Reading variable-size records of auxiliary jobs

The skip routine is independent of the degree. Each permutation
is a counted list of unary entries. Products and nested lists can
therefore be read without a separate tape of field widths.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Transport

open GI.RAM GI.RAM.Formula GI.RAM.First.Restrict GI.Faithful

/-- A total bounded reader. Unsuccessful reads can still advance. -/
structure Cursor where
  skip : Bits → Bits
  short : ∀ w, (skip w).length ≤ w.length
  word : ∀ {α : Type} {Γ : Context α} {w : α → Bits}, Word Γ w →
    Word Γ (fun i => skip (w i))

namespace Cursor

variable {α : Type} {Γ : Context α} {w tail : α → Bits} {n : α → ℕ}
    {X Y : Type} {c : Codec X} {d : Codec Y} {a b : Cursor}

def unary : Cursor where
  skip w := afterFields w 1
  short w := afterFields_length w _
  word h := h.afterFields (Num.const _ 1)

def pair (a b : Cursor) : Cursor where
  skip w := b.skip (a.skip w)
  short w := (b.short _).trans (a.short w)
  word h := b.word (a.word h)

def option (a : Cursor) : Cursor where
  skip w := if w.headD false then a.skip w.tail else w.tail
  short w := by
    have ht : w.tail.length ≤ w.length := by rw [List.length_tail]; omega
    split
    · exact (a.short _).trans ht
    · exact ht
  word := by
    intro α Γ w h
    have ht : Word Γ (fun i => (w i).tail) :=
      (h.drop (Num.const _ 1)).congr (fun _ => List.drop_one)
    exact h.iteTop (a.word ht) ht

theorem many (a : Cursor) (hw : Word Γ w) (hn : Num Γ n) :
    Word Γ (fun i => vectorSuffix a.skip (w i) (n i)) := by
  let v := fun i k => a.skip^[k] (afterFields (w i) 1)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  refine Word.iterate (v := v) (hw.afterFields (Num.const _ 1)) hn ?_ hw.length ?_
  · exact (a.word (Word.input Δ none)).congr (fun _ =>
      (Function.iterate_succ_apply' ..).symm)
  · exact fun i k _ => (iter_length a.short _ k).trans (afterFields_length _ _)

def list (a : Cursor) : Cursor where
  skip w := vectorSuffix a.skip w (field w 0)
  short w := (iter_length a.short _ _).trans (afterFields_length w _)
  word h := a.many h h.headField

def Accepts (a : Cursor) (c : Codec X) := Skips c a.skip

theorem nat : unary.Accepts Codec.nat := after_one

theorem Accepts.pair (ha : a.Accepts c) (hb : b.Accepts d) :
    (a.pair b).Accepts (c.pair d) := by
  intro z t
  change b.skip (a.skip ((c.put z.1 ++ d.put z.2) ++ t)) = t
  rw [List.append_assoc,ha z.1,hb z.2]

theorem Accepts.option (ha : a.Accepts c) : a.option.Accepts c.option := by
  rintro (_ | z) t
  · rfl
  · exact ha z t

theorem Accepts.list (ha : a.Accepts c) : a.list.Accepts c.list := by
  intro xs t
  change vectorSuffix a.skip ((Codec.nat.put xs.length ++ xs.flatMap c.put) ++ t)
    (field ((Codec.nat.put xs.length ++ xs.flatMap c.put) ++ t) 0) = t
  rw [List.append_assoc,field_zero,vectorSuffix,after_one]
  exact Skips.many ha _ _

theorem perm (n : ℕ) : unary.list.Accepts (Codec.permutation n) := by
  intro σ t
  let l := (List.ofFn (⇑σ)).map (fun x => x.val + 1)
  have he : (Codec.permutation n).put σ = Codec.nat.list.put l := by
    rw [permutation_fields,tableValues,fields_cons]
    change _ = Codec.nat.put l.length ++ l.flatMap Codec.nat.put
    rw [show l.length = n by simp [l]]
    rfl
  rw [he]
  exact nat.list _ _

theorem coset (n : ℕ) : (unary.list.list.pair unary.list).Accepts (Payload.cosetCodec n) :=
  fun z t => ((perm n).list.pair (perm n)) (z.generators,z.rep) t

theorem cut {B : α → Type} {C : ∀ i, Codec (B i)}
    (ha : ∀ i, a.Accepts (C i)) {x : ∀ i, B i}
    (hw : Word Γ (fun i => (C i).put (x i) ++ tail i)) :
    Word Γ (fun i => (C i).put (x i)) ∧ Word Γ tail := by
  have ht : Word Γ tail := (a.word hw).congr (fun i => ha i (x i) (tail i))
  exact ⟨(before_word hw ht).congr (fun _ => before_append _ _),ht⟩

end Cursor
end GI.Quartic.Large.Linear.Jobs.Transport
