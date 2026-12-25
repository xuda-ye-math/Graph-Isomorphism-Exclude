module

public import GIMachine.Quartic.Solvable.Family.Packet
public import GIMachine.Quartic.Solvable.Cut.Project
public import GIMachine.First.Restrict.Select

@[expose] public section

/-!
# Accessing one matrix in a spanning family

Block lengths are not fixed. Each step reads the current row count
and skips that many complete rows. The remaining suffix is always
bounded by the original packet, even if every block is empty.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Family

open Formula GI.RAM.Quartic

def advance (t : ℕ) (w : Bits) := afterFields w (field w 0 * (t + 1) + 1)

theorem skip (F : Frame) (xs : List F.N.V) (tail : Bits) :
    advance F.N.coords.tests.length (F.rows xs ++ tail) = tail := by
  have e : F.rows xs = Codec.nat.put xs.length ++ xs.flatMap F.row :=
    Coeff.matrix_eq xs F.N.coords.tests (fun x c => c x)
  rw [advance, e, List.append_assoc, field_zero, Restrict.after_succ]
  exact F.skipRows xs tail 0

private theorem suffix (F : Frame) (xs : List (List F.N.V)) (i : Fin xs.length) :
    ∃ tail, (advance F.N.coords.tests.length)^[i.val] (xs.flatMap F.rows) =
      F.rows (xs.get i) ++ tail := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero => exact ⟨xs.flatMap F.rows, rfl⟩
    | succ j =>
      rw [Fin.val_succ, Function.iterate_succ_apply, List.flatMap_cons, skip]
      exact ih j

theorem entry (F : Frame) {k : ℕ} (B : F.N.Family k) (i : Fin B.size) :
    let s := advance F.N.coords.tests.length
    let t := Restrict.vectorSuffix s (packet F B) i.val
    Restrict.before t (s t) = F.rows (B.block i) := by
  let j := i.cast (List.length_ofFn (f := B.block)).symm
  obtain ⟨tail, e⟩ := suffix F (List.ofFn B.block) j
  simp only [j, Fin.val_cast, List.get_eq_getElem, List.getElem_ofFn] at e
  have hs : (List.ofFn fun i => F.rows (B.block i)).flatten =
      (List.ofFn B.block).flatMap F.rows := by
    rw [List.flatMap_def, List.map_ofFn]
    rfl
  dsimp only
  rw [Restrict.vectorSuffix, packet_eq, Restrict.after_one, hs, e, skip, Restrict.before_append]

variable {α : Type} {Γ : Context α} {t n : α → ℕ} {w : α → Bits}

private theorem nextWord (ht : Num Γ t) (hw : Word Γ w) :
    Word Γ (fun a => advance (t a) (w a)) :=
  hw.afterFields ((hw.headField.mul (ht.add (Num.const _ 1))).add (Num.const _ 1))

private theorem suffixWord (ht : Num Γ t) (hw : Word Γ w) (hn : Num Γ n) :
    Word Γ (fun a => Restrict.vectorSuffix (advance (t a)) (w a) (n a)) := by
  let v := fun a j => (advance (t a))^[j] (afterFields (w a) 1)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  refine Word.iterate (v := v) (hw.afterFields (Num.const _ 1)) hn ?_ hw.length ?_
  · have ht' : Num Δ (fun z => t z.1) := ht.pull Prod.fst some (fun _ _ => rfl)
    exact (nextWord ht' (Word.input Δ none)).congr (fun _ =>
      (Function.iterate_succ_apply' ..).symm)
  · intro a j _
    have hs : ∀ b, (advance (t a) b).length ≤ b.length := fun _ => afterFields_length _ _
    exact (Restrict.iter_length hs _ j).trans (afterFields_length _ _)

variable {F : α → Frame} {k : α → ℕ}

theorem read (h : Data Γ F) (B : ∀ a, (F a).N.Family (k a))
    (hb : Word Γ (fun a => packet (F a) (B a))) (i : ∀ a, Fin (B a).size)
    (hi : Num Γ (fun a => (i a).val)) : Word Γ (fun a => (F a).rows ((B a).block (i a))) := by
  have hw := suffixWord h.width hb hi
  exact (Restrict.before_word hw (nextWord h.width hw)).congr fun a => entry (F a) (B a) (i a)

end GI.RAM.First.Quartic.Inflation.Solvable.Family
