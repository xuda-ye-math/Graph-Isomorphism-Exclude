module

public import GIMachine.First.Quartic.LabelCells.Inputs
public import GIMachine.First.Listed.Pack.Word

@[expose] public section

/-!
# Reading and reversing a sequence of optional constraints

The inner list is processed from the last element to the first. We
reverse the order of the frames while keeping their payloads intact.
-/

namespace GI.RAM.First.Quartic.LabelCells

open GI.Faithful GI.Tables GI.RAM.Formula GI.RAM.First.Labels
open GI.RAM.First.Listed (wire bundle)
open GI.RAM.First.Listed.Merge (stream)

def stacked (p : ℕ) (xs : Bits) : Bits :=
  ((List.range (field xs 0)).flatMap
    fun i => (Driver.frame (Listed.Merge.entry p xs i)).reverse).reverse

variable {G : Type} [Group G] {d p : ℕ} (R : Numbered d p G) (l : List (Answer G))

theorem stacked_eq : stacked p (stream R l) = bundle R l := by
  have hn : field (stream R l) 0 = l.length := by rw [Listed.Merge.stream_eq,field_zero]
  have rows := Meet.produce_list
    (fun i => (Driver.frame (Listed.Merge.entry p (stream R l) i)).reverse)
    l (fun z => (Driver.frame (wire R z)).reverse)
    (fun j => by rw [Listed.Merge.entry_eq]; rfl)
  rw [stacked,hn,rows]
  exact Listed.Pack.reverse_flat _ (fun z => Driver.frame (wire R z))

theorem count_le : l.length ≤ (bundle R l).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [Listed.bundle_cons,List.length_cons,List.length_append,Driver.frame_length]
    omega

theorem stacked_word {α : Type} {Γ : Context α} {n : α → ℕ} {xs : α → Bits}
    (hn : Num Γ n) (hx : Word Γ xs) :
    Word Γ (fun i => stacked (n i) (xs i)) :=
  (Word.tabulate' hx.headField (Listed.Pack.frame_word
    (Listed.Merge.entry_word hn.lift hx.lift (Num.index Γ))).reverse).reverse

end GI.RAM.First.Quartic.LabelCells
