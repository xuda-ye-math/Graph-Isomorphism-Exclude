module

public import GIE.Arrays.Packing

@[expose] public section

/-! # Selecting between polynomially computed words -/

noncomputable section
namespace GIE.Arrays

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}

variable {P : α → Prop} [∀ i, Decidable (P i)]

theorem Truth.word (a : Truth Γ P) {x y : α → Bits} (b : Word Γ x) (c : Word Γ y) :
    Word Γ (fun i => if P i then x i else y i) := by
  apply (Word.iteEq a (Num.const _ 1) b c).congr
  intro i
  simp [bit_eq]

theorem Truth.number (a : Truth Γ P) (b : Num Γ n) (c : Num Γ m) :
    Num Γ (fun i => if P i then n i else m i) :=
  Word.congr (a.word b.ones c.ones) fun i => by by_cases h : P i <;> simp [h]

end GIE.Arrays
