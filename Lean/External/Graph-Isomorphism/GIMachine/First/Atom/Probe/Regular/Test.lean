module

public import GIMachine.First.Atom.Probe.Regular.Bound
public import GIMachine.First.Atom.View
public import GIMachine.First.Image.Normal
public import GIMachine.First.Scan.Iterate

@[expose] public section

/-!
# Compiling the predicate for a regular normal subgroup

Duplicate each permutation into the two scan columns and read the leading
option tag. The scan cap is the degree of the action. Nothing in the
machine uses a unary encoding of the potentially much larger group order.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe.Regular

open Formula Image
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {n cap : α → ℕ}
    {xs : (a : α) → List (Perm (n a))}

theorem columns_word (h : PermList Γ xs) (hn : Num Γ n) :
    Scan.Batch Γ (fun a => columns (xs a)) := by
  have entry := h.entries hn
  have pair : Scan.Record (Γ.bindFin fun a => (xs a).length)
      (fun z => ((xs z.1).get z.2, (xs z.1).get z.2)) := ⟨entry,entry⟩
  let c := fun a => (Tables.Packet.columnCodec (n a) (n a)).put
  have data := Restrict.flatMap_word (l := xs) (f := fun a p => c a (p,p)) h.count pair.word
  apply (h.count.put.append data).congr
  intro a
  change _ = Codec.nat.put (columns (xs a)).length ++ (columns (xs a)).flatMap (c a)
  rw [columns, List.length_map, List.flatMap_map]

theorem tag_num {l : (a : α) → Option (Tables.Columns (n a) (n a))}
    (h : Scan.Optional Γ l) :
    Num Γ (fun a => bit ((l a).isSome = true)) := by
  apply (Word.iteTop h (Word.bit Γ true) (Word.const Γ [])).length.congr
  intro a
  cases l a with
  | none => exact (bit_false Bool.false_ne_true).symm
  | some xs => exact (bit_true rfl).symm

theorem order_le (v : α → View) (l : ∀ a, List (v a).G)
    (hn : Num Γ (fun a => (v a).n)) (hc : Num Γ cap)
    (hl : PermList Γ (fun a => (l a).map (v a).act)) :
    Num Γ (fun a => bit ((v a).D.order (l a) ≤ cap a)) := by
  apply (tag_num (Scan.optional_result hn hn hc (columns_word hl hn))).congr
  intro a
  rw [(v a).D.order_eq, state_iff _ (v a).faithful]

theorem test (v : α → View) (s : ∀ a, List (v a).G) (g : ∀ a, (v a).G)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    Num Γ (fun a => bit (g a ≠ 1 ∧
      (v a).D.order ((v a).D.normal (s a) [g a]) ≤ Fintype.card (v a).X)) := by
  have single := (PermList.empty (fun a => (v a).n)).cons hg
  have hnormal : PermList Γ (fun a => ((v a).D.normal (s a) [g a]).map (v a).act) := by
    apply Word.congr (hs.normal single hn)
    intro a
    simp only [Service.Domain.normal, Image.normal_map _ (v a).D.faithful _ (v a).D.covers
      _ (v a).faithful (v a).size]
    rfl
  have size := order_le v (fun a => (v a).D.normal (s a) [g a]) hn hn hnormal
  have d := hg.distance_num (Scan.Table.identity hn) hn
  apply (d.iteEq (Num.const _ 0) (Num.const _ 0) size).congr
  intro a
  simp only [Scan.distance_eq, map_eq_one_iff _ (v a).faithful, (v a).size]
  by_cases he : g a = 1 <;> simp [he,bit]

end GI.RAM.First.Atom.Probe.Regular
