module

public import GIMachine.Graph.Recovery.EdgeProgram

@[expose] public section

/-!
# Writing the degree header and labeled neighbors of a computed row
-/

namespace GI.RAM.Recovery
open Formula First.Image

variable {α : Type} {Γ : Context α} {n : α → ℕ}

theorem select_flat {k : ℕ} (P : Fin k → Bool) (w : Fin k → Bits) :
    (List.ofFn fun i => if bit (P i = true) = 1 then w i else []).flatten =
      ((List.finRange k).filter P).flatMap w := by
  simp only [List.ofFn_eq_map,bit_eq]
  generalize List.finRange k = l
  induction l with
  | nil => rfl
  | cons x l ih => cases h : P x <;> simp [h,ih]

theorem emit_row (hn : Num Γ n) {P : (a : α) → Fin (n a) → Bool}
    (hp : Num (Γ.bindFin n) (fun z => bit (P z.1 z.2 = true))) :
    Word Γ (fun a => (Codec.label _).list.put ((List.finRange _).filter (P a))) := by
  have pick (f : ∀ a, Fin (n a) → Bits)
      (h : Word (Γ.bindFin n) (fun z => f z.1 z.2)) :
      Word Γ (fun a => ((List.finRange _).filter (P a)).flatMap (f a)) :=
    (Word.tabulateFin hn (f := fun a i => if bit (P a i = true) = 1 then f a i else [])
      (Word.iteEq hp (Num.const _ 1) h (Word.const _ []))).congr
        (fun _ => select_flat _ _)
  have count := pick (fun _ _ => [true]) (Word.bit _ true)
  have len : Num Γ (fun a => ((List.finRange _).filter (P a)).length) := by
    apply count.length.congr
    intro a
    simp [List.flatMap_def]
  exact len.put.append (pick (fun _ i => (Codec.label _).put i)
    (((Num.finIndex Γ n).add (Num.const _ 1)).put))

theorem emit_rows {s : ∀ a, Rows (n a)} (hn : Num Γ n)
    (h : Word (Γ.bindFin n) (fun z => (Codec.label _).list.put (s z.1 z.2))) :
    Word Γ (fun a => (Codec.rows _).put (s a)) := by
  apply (hn.put.append (Word.tabulateFin hn
    (f := fun a i => (Codec.label _).list.put (s a i)) h)).congr
  intro a
  change _ = Codec.nat.put (List.ofFn (s a)).length ++
    (List.ofFn (s a)).flatMap (Codec.label _).list.put
  rw [List.length_ofFn,List.flatMap_def,List.map_ofFn]
  rfl

end GI.RAM.Recovery
