module

public import GIE.Arrays.Basic
public import GIMachine.Quartic.Affine.Principal.Bits

@[expose] public section

/-! # Truth values, counts and bounded quantifiers -/

noncomputable section
namespace GIE.Arrays

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}

open GIE.Closure

variable {P Q : α → Prop}

def Truth (Γ : Context α) (P : α → Prop) := Num Γ (fun i => bit (P i))

def binary (P : Prop) := Codec.nat.put (bit P)

theorem binary_size (P : Prop) : (binary P).length ≤ 2 := by
  rw [binary,Codec.nat_length]
  by_cases e : P <;> simp [bit,e]

namespace Truth

theorem write (h : Truth Γ P) : Word Γ (fun i => binary (P i)) := Num.put h

theorem read (h : Word Γ (fun i => binary (P i))) : Truth Γ P :=
  h.headField.congr fun i => by simpa [binary] using field_zero (bit (P i)) []

theorem lift (h : Truth Γ P) (m : α → ℕ) : Truth (Γ.bindFin m) (fun z => P z.1) :=
  Num.liftFin h m

theorem iff (h : Truth Γ P) (e : ∀ i, P i ↔ Q i) : Truth Γ Q :=
  Num.congr h (fun i => congrArg bit (propext (e i)))

theorem eq {x y : α → Bits} (a : Word Γ x) (b : Word Γ y) : Truth Γ (fun i => x i = y i) :=
  GI.RAM.First.Quartic.Inflation.Affine.Principal.equal_num a b

theorem num (a : Num Γ n) (b : Num Γ m) : Truth Γ (fun i => n i = m i) := bit_eq_num a b

theorem less (a : Num Γ n) (b : Num Γ m) : Truth Γ (fun i => n i < m i) := by
  apply (a.iteLt b (.const _ 1) (.const _ 0)).congr
  intro i
  by_cases h : n i < m i <;> simp [bit,h]

theorem same {x y : ∀ i, Fin (n i)} (a : Num Γ (fun i => (x i).val))
    (b : Num Γ (fun i => (y i).val)) : Truth Γ (fun i => x i = y i) :=
  (num a b).iff (fun _ => Fin.val_inj)

theorem neg (a : Truth Γ P) : Truth Γ (fun i => ¬P i) := bit_not a

theorem both (a : Truth Γ P) (b : Truth Γ Q) : Truth Γ (fun i => P i ∧ Q i) := bit_and a b

theorem either (a : Truth Γ P) (b : Truth Γ Q) : Truth Γ (fun i => P i ∨ Q i) :=
  Columns.disjunction a b

theorem imp (a : Truth Γ P) (b : Truth Γ Q) : Truth Γ (fun i => P i → Q i) :=
  (a.neg.either b).iff fun _ => imp_iff_not_or.symm

variable {F : ∀ i, Fin (n i) → Prop}

theorem all (hn : Num Γ n) (a : Truth (Γ.bindFin n) (fun z => F z.1 z.2)) :
    Truth Γ (fun i => ∀ j, F i j) := bit_forall hn a

theorem any (hn : Num Γ n) (a : Truth (Γ.bindFin n) (fun z => F z.1 z.2)) :
    Truth Γ (fun i => ∃ j, F i j) := bit_exists hn a

theorem count (hn : Num Γ n) (a : Truth (Γ.bindFin n) (fun z => F z.1 z.2)) :
    Num Γ (fun i => amount (F i)) := by
  classical
  apply (Num.sumFin hn (f := fun i j => bit (F i j)) a).congr
  intro i
  rw [amount_sum]
  exact Finset.sum_congr rfl (fun j _ => by by_cases h : F i j <;> simp [bit,h])

end Truth

end GIE.Arrays
