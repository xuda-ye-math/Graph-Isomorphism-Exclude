module

public import GIMachine.First.Affine.Refine.Packet

@[expose] public section

/-!
# Emitting a counted series from the terminal intervals

Each index contributes at most one endpoint. The first pass counts
the contributing indices. Concatenating the corresponding lists in
the same index order then gives the exact payload of the series.
-/

namespace GI.RAM.First.Affine.Refine

open Formula GI.Tables.Fixed

variable {α : Type} {Γ : Context α} {d k : α → ℕ} {x : ∀ a, ImageTask (d a) (k a)}

theorem emit_word (S : ∀ a, Span (x a)) {i : α → ℕ}
    (h : Image.Data Γ x) (hw : Word Γ (fun a => (S a).wire)) (hi : Num Γ i) :
    Num Γ (fun a => ((S a).result (i a)).length) ∧
    Word Γ (fun a => ((S a).result (i a)).flatMap (Codec.permutation (x a).b).list.put) := by
  obtain ⟨hb,hu⟩ := endpoints (S := S) h hw
  have ord := order_num h hb (fun a =>
    (Subgroup.card_le_of_le (S a).lt.le).trans (S a).cap)
  constructor
  · apply (hi.iteEq ord (Num.const _ 1) (Num.const _ 0)).congr
    intro a
    rw [Span.result, emit]
    split <;> rfl
  · apply (Word.iteEq hi ord hu (Word.const _ [])).congr
    intro a
    rw [Span.result, emit]
    split
    · rw [List.flatMap_singleton]
      rfl
    · rfl

theorem leaf_word (D : ∀ a, Splitter (d a) (k a)) (S : ∀ a, Span (x a)) {i : α → ℕ}
    (h : Image.Data Γ x)
    (hw : Word Γ (fun a => ((S a).path (D a) (i a) ((x a).b*(x a).b+1)).wire))
    (hi : Num Γ i) :
    let T := fun a => ((D a).refineBelow (x a) (S a).bot (S a).top (S a).lt).1
    Num Γ (fun a => (leaf (T a) (i a)).length) ∧
    Word Γ (fun a => (leaf (T a) (i a)).flatMap (Codec.permutation (x a).b).list.put) := by
  obtain ⟨hn,hv⟩ := emit_word (fun a =>
    (S a).path (D a) (i a) ((x a).b*(x a).b+1)) h hw hi
  exact ⟨hn.congr (fun a => by rw [Span.terminal]), hv.congr (fun a => by rw [Span.terminal])⟩

theorem series_word {B U : ∀ a, Node (x a)} (T : ∀ a, Prefix (B a) (U a))
    {n : α → ℕ} (hn : Num Γ n) (upper : ∀ a, Nat.card (U a).group ≤ n a)
    (hc : Num (Γ.bindFin n) (fun z => (leaf (T z.1) z.2.val).length))
    (hv : Word (Γ.bindFin n) (fun z =>
      (leaf (T z.1) z.2.val).flatMap (Codec.permutation (x z.1).b).list.put)) :
    Word Γ (fun a => series (T a)) := by
  have len : Num Γ (fun a => (chain (T a)).length) := by
    apply (Num.sumFin hn (f := fun a i => (leaf (T a) i.val).length) hc).congr
    intro a
    rw [← leaves (T a) (n a) (upper a), List.length_flatten, List.map_ofFn, Fin.sum_ofFn]
    rfl
  apply Word.append len.put
  apply (Word.tabulateFin hn (f := fun a i =>
    (leaf (T a) i.val).flatMap (Codec.permutation (x a).b).list.put) hv).congr
  intro a
  rw [← leaves (T a) (n a) (upper a), Scan.flatten_bits, List.map_ofFn]
  rfl

end GI.RAM.First.Affine.Refine
