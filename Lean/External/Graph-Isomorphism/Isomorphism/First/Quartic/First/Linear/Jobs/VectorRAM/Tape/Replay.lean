module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Tape.Path

@[expose] public section

/-!
# Executing bounded traces with a uniform local procedure

Every transition is implemented on the preceding state, also after
extending the register context. The trace itself is a proof witness.
The only runtime inputs are the initial state and the two bounds.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Tape

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α β : Type} {Γ : Formula.Context α}

def Executes (Γ : Formula.Context α) (R : α → Relation) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (u : β → Bits) (l : β → Script) (v : β → Bits),
      (∀ i, R (e i) (u i) (l i) (v i)) →
      Word Δ u → Plays Δ l v

theorem replay {R : α → Relation} {u v : α → Bits} {l : α → Script} {N B : α → ℕ}
    (execute : Executes Γ R) (start : Word Γ u) (hn : Num Γ N) (hb : Num Γ B)
    (trace : ∀ i, ∃ n ≤ N i, Path (R i) (B i) (u i) (l i) (v i) n)
    (stay : ∀ i, R i (v i) [] (v i)) : Plays Γ l v := by
  have padded (i : α) : Path (R i) (B i) (u i) (l i) (v i) (N i) := by
    obtain ⟨_,le,h⟩ := trace i
    exact h.pad (stay i) le
  choose s f first last scripts steps small using fun i => (padded i).sequence
  let p := fun i (j : Fin (N i)) => f i j.val
  have update : Fold.Turn Γ N p s := by
    intro β Δ e inc j _ state
    exact execute inc _ _ _ (fun i => steps (e i) (j i).val (j i).isLt) state
  have init : Word Γ (fun i => s i 0) := start.congr fun i => (first i).symm
  exact (Plays.fold init hn update hb small).congr scripts last

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Tape

