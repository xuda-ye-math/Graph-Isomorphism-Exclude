module

public import GIMachine.Graph.Rooted.Pair.Mask
public import GIMachine.Graph.Rooted.Expressions.Picture

@[expose] public section

/-!
# Bit programs for the two matrices and the current mask

The graph order, root labels and three data words can be arbitrary
computed expressions. The same formula runs on any pair of matrices
and emits a headerless mask after a layer.
-/

namespace GI.Graph.Rooted.Pair

open GI.RAM.Formula

variable {α : Type} {Γ : Context α} {n a b i j : α → ℕ} {g h m : α → Bits} {p : α → Picture}

theorem readEdge_num (hn : Num Γ n) (hg : Word Γ g) (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun x => readEdge (n x) (g x) (i x) (j x)) :=
  Num.iteEq (hg.field ((hi.mul hn).add hj)) (Num.const _ 1) (Num.const _ 1) (Num.const _ 0)

theorem adj_num (hn : Num Γ n) (hg : Word Γ g) (hh : Word Γ h)
    (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun x => edges (n x) (readEdge (n x) (g x)) (readEdge (n x) (h x)) (i x) (j x)) := by
  have left := readEdge_num hn hg hi hj
  have right := readEdge_num hn hh (hi.sub hn) (hj.sub hn)
  have zero := Num.const Γ 0
  exact Num.iteLt hj (hn.add hn)
    (Num.iteLt hi hn (Num.iteLt hj hn left zero)
      (Num.iteLt hi (hn.add hn) (Num.iteLt hj hn zero right) zero)) zero

theorem picture_computable (hn : Num Γ n) (hg : Word Γ g) (hh : Word Γ h) (hm : Word Γ m) :
    Picture.Computable Γ (fun x => picture (n x) (g x) (h x) (m x)) := by
  have idx := Num.index Γ
  exact ⟨hn.add hn,
    Num.iteLt idx (hn.add hn).lift (hm.lift.field idx) (Num.const _ 0),
    adj_num hn.lift.lift hg.lift.lift hh.lift.lift idx.lift (Num.index Γ.bind)⟩

theorem start_word (hn : Num Γ n) (ha : Num Γ a) (hb : Num Γ b) :
    Word Γ (fun x => start (n x) (a x) (b x)) := by
  have idx := Num.index Γ
  have one := Num.const Γ.bind 1
  have second := Num.iteEq idx (hn.add hb).lift one (Num.const _ 0)
  exact Word.tabulate' (hn.add hn) (Num.iteEq idx ha.lift one second).put

theorem advance_word (hp : Picture.Computable Γ p) :
    Word Γ (fun x => advance (p x)) :=
  Word.tabulate' hp.order hp.next.vertices.put

end GI.Graph.Rooted.Pair
