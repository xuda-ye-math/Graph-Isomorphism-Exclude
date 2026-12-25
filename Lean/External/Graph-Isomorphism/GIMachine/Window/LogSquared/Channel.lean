module

public import GIMachine.Graph.Rooted.Formula.Vector
public import GIMachine.Stacks.Binary

@[expose] public section

/-!
# Polynomial bit formulas for the two stack alphabets

Every false terminates a letter. Its preceding bit is the letter's
value, with a virtual false immediately before the stream.
-/

namespace GI.RAM.Formula
open Stacks
variable {α : Type} {Γ : Context α} {w : α → Bits}

def pairs (b : Bool) (w : Bits) (f : Bool → Bool → Bits) :=
  (List.range w.length).flatMap fun i =>
    f (((b::w).drop i).headD false) ((w.drop i).headD false)

theorem pairs_cons (b t : Bool) (w : Bits) (f : Bool → Bool → Bits) :
    pairs b (t::w) f = f b t ++ pairs t w f := by
  rw [pairs,List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
  simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons]
  rfl

theorem pack_eq (w : Bits) (b : Bool) :
    pairs b w (fun _ t => if t then [true,false] else [false]) = Binary.word w := by
  induction w generalizing b with
  | nil => rfl
  | cons t w ih => rw [pairs_cons,ih]; cases t <;> rfl

theorem unpack_eq (w : Bits) :
    pairs false (Binary.word w) (fun b t => if t then [] else [b]) = w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    cases t with
    | false => rw [Binary.false_bit,pairs_cons,ih]; rfl
    | true => rw [Binary.true_bit,pairs_cons,pairs_cons,ih]; rfl

theorem Word.pack (h : Word Γ w) : Word Γ (fun i => Binary.word (w i)) := by
  have t := (h.lift.drop (Num.index Γ)).iteTop
    (Word.const _ [true,false]) (Word.const _ [false])
  exact (Word.tabulate' h.length t).congr (fun i => pack_eq (w i) false)

theorem Word.unpack (h : Word Γ (fun i => Binary.word (w i))) : Word Γ w := by
  let prev := (Word.bit Γ false).append h
  have v := (prev.lift.drop (Num.index Γ)).iteTop (Word.bit _ true) (Word.bit _ false)
  have t := (h.lift.drop (Num.index Γ)).iteTop (Word.const _ []) v
  apply (Word.tabulate' h.length t).congr
  intro i
  conv_rhs => rw [← unpack_eq (w i)]
  unfold pairs
  have hb (b : Bool) : (if b then [true] else [false]) = [b] := by cases b <;> rfl
  simp only [List.singleton_append, hb]

end GI.RAM.Formula
