module

public import GIMachine.First.Factor.Columns

@[expose] public section

/-!
# Closed formulas for the two ordered point rosters
-/

namespace GI.RAM.First.Factor

open Formula GI.Tables Atom

variable {α : Type} {Γ : Context α} {s b : α → ℕ}

theorem initial_word (hs : Num Γ s) (hb : Num Γ b) :
    Word Γ (fun a => Codec.nat.list.put
      ((initial (s a) (b a)).map fun i => ((view (s a) (b a)).e i).val)) := by
  apply (Word.vector hb (f := fun a i => s a + i.val)
    ((hs.liftFin b).add (Num.finIndex Γ b))).congr
  intro a
  change Codec.nat.list.put (List.ofFn (fun i : Fin (b a) => s a + i.val)) = _
  rw [List.ofFn_eq_map,initial,List.map_map]
  rfl

theorem rest_word (b : α → ℕ) (hs : Num Γ s) :
    Word Γ (fun a => Codec.nat.list.put
      ((rest (s a) (b a)).map fun i => ((view (s a) (b a)).e i).val)) := by
  apply (Word.vector hs (f := fun _ i => i.val) (Num.finIndex Γ s)).congr
  intro a
  change Codec.nat.list.put (List.ofFn (fun i : Fin (s a) => i.val)) = _
  rw [List.ofFn_eq_map,rest,List.map_map]
  rfl

end GI.RAM.First.Factor
