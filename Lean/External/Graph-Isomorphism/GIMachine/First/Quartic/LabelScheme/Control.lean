module

public import GIMachine.First.Quartic.LabelScheme.Tree
public import GIMachine.First.Quartic.LabelScheme.Trace
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Postorder evaluation of a binary fold

The continuation for a left call keeps the right key. The continuation
for a right call keeps the completed left answer. An instruction on
return never looks inside a key or inside an answer.
-/

namespace GI.RAM.First.Quartic.LabelScheme.Tree

open Formula First.Labels

universe u

variable {ι : Type u} (S : System ι)

def visit (x t : Bits) := Codec.nat.put 0 ++ pair x t
def back (x t : Bits) := Codec.nat.put 1 ++ pair x t
def save (k : ℕ) (p z t : Bits) := Codec.nat.put k ++ pair p (pair z t)

def dispatch (i : ι) (t : Bits) : Choice ι → Bits
  | .leaf => back (S.answer i) t
  | .fork p l r => visit (S.key l) (save 0 p (S.key r) t)

def Ready :=
  ∀ {α : Type} {Γ : Context α} (e : α → ι) (t : α → Bits),
    Word Γ (fun i => S.key (e i)) → Word Γ t →
      Word Γ (fun i => dispatch S (e i) (t i) (S.branch (e i)))

structure Op (ι : Type u) where
  i : ι
  start : Bool
  left : Bool
  p : Bits
  extra : Bits
  value : Bits
  tail : Bits

def run : Action (Op ι) where
  src q := if q.start then visit (S.key q.i) q.tail
    else back q.value (save (if q.left then 0 else 1) q.p q.extra q.tail)
  dst q := if q.start then dispatch S q.i q.tail (S.branch q.i)
    else if q.left then visit q.extra (save 1 q.p q.value q.tail)
    else back (q.p ++ pair q.extra q.value) q.tail

section

variable {α : Type} {Γ : Context α} {p x t z : α → Bits}

theorem visit_word (hx : Word Γ x) (ht : Word Γ t) :
    Word Γ (fun a => visit (x a) (t a)) :=
  (Num.const _ 0).put.append (writePair hx ht)

theorem back_word (hx : Word Γ x) (ht : Word Γ t) :
    Word Γ (fun a => back (x a) (t a)) :=
  (Num.const _ 1).put.append (writePair hx ht)

theorem save_word (k : ℕ) (hp : Word Γ p) (hz : Word Γ z) (ht : Word Γ t) :
    Word Γ (fun a => save k (p a) (z a) (t a)) :=
  (Num.const _ k).put.append (writePair hp (writePair hz ht))

theorem resume {b : α → Bool}
    (h : Word Γ (fun a => back (x a) (save (if b a then 0 else 1) (p a) (z a) (t a)))) :
    Word Γ (fun a => if b a then visit (z a) (save 1 (p a) (x a) (t a))
      else back (p a ++ pair (z a) (x a)) (t a)) := by
  obtain ⟨hx,hr⟩ := readPair (readNat h).2
  obtain ⟨hk,hf⟩ := readNat hr
  obtain ⟨hp,hg⟩ := readPair hf
  obtain ⟨hz,ht⟩ := readPair hg
  apply (Word.iteEq hk (Num.const _ 0) (visit_word hz (save_word 1 hp hx ht))
    (back_word (hp.append (writePair hz hx)) ht)).congr
  intro i
  cases hb : b i <;> simp only [Bool.false_eq_true,ite_false,ite_true,one_ne_zero]

end

theorem step {S : System ι} (hs : Ready S) : Transform (run S).src (run S).dst := by
  intro α Γ e h
  have tag : Num Γ (fun i => if (e i).start then 0 else 1) := by
    apply h.headField.congr
    intro i
    cases he : (e i).start <;> simp only [run,he,Bool.false_eq_true,ite_false,ite_true,
      visit,back,field_zero]
  have test : Num Γ (fun i => Image.bit ((e i).start = true)) := by
    apply (bit_eq_num tag (Num.const _ 0)).congr
    intro i
    cases he : (e i).start <;> simp
  apply Image.cases_word test
  · let u := @Subtype.val α (fun i => (e i).start = true)
    have hx : Word (Γ.reindex u) (fun j => visit (S.key (e j.val).i) (e j.val).tail) := by
      apply (h.reindex u).congr
      intro j
      simp only [u,Function.comp_apply,run,j.property,ite_true]
    obtain ⟨hk,ht⟩ := readPair (readNat hx).2
    apply (hs (fun j => (e j.val).i) _ hk ht).congr
    intro j
    simp only [run,j.property,ite_true]
  · let u := @Subtype.val α (fun i => ¬(e i).start = true)
    have hx : Word (Γ.reindex u) (fun j => back (e j.val).value
        (save (if (e j.val).left then 0 else 1) (e j.val).p (e j.val).extra (e j.val).tail)) := by
      apply (h.reindex u).congr
      intro j
      simp only [u,Function.comp_apply,run,j.property,Bool.false_eq_true,ite_false]
    apply (resume hx).congr
    intro j
    simp only [run,j.property,Bool.false_eq_true,ite_false]

end GI.RAM.First.Quartic.LabelScheme.Tree
