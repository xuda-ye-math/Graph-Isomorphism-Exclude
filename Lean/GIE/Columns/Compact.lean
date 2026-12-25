module

public import GIE.Columns.Trim

@[expose] public section

/-! # Computing any level by iterated trimming with an explicit word bound -/

noncomputable section
namespace GIE.Columns

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.FiniteAlgebra GIE.Transport GIE.Wire

variable {α : Type} {Γ : Context α} {n m u p : α → ℕ}

theorem trimmed [∀ i, Fact (p i).Prime] {A : ∀ i, Support (u i)}
    (hp : Num Γ p) (hu : Num Γ u) (ha : Listed Γ A) (hm : Num Γ m) :
    Written Γ (fun i => compact (ZMod (p i)) (A i).family (List.finRange (u i)) (m i)) := by
  let l := fun i j => compact (ZMod (p i)) (A i).family (List.finRange (u i)) j
  let v := fun i j => code (l i j)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have z : Word Γ (fun i => v i 0) := choose hp hu (A := A) ha (seed hu)
  have step : Word Δ (fun t => v t.1 (t.2+1)) := by
    have hp' := hp.pull (Δ := Δ) Prod.fst some (fun _ _ => rfl)
    have hu' := hu.pull (Δ := Δ) Prod.fst some (fun _ _ => rfl)
    have ha' : Listed Δ (u := fun t => u t.1) (fun t => A t.1) :=
      Word.pull ha Prod.fst some (fun _ _ => rfl)
    have prev : Written Δ (u := fun t => u t.1) (fun t => l t.1 t.2) := Word.input Δ none
    have pq := square_list (Γ := Δ) (u := fun t => u t.1) (l := fun t => l t.1 t.2) hu' prev
    have hh := choose (Γ := Δ) (p := fun t => p t.1) (u := fun t => u t.1) (l := fun t => pairs (l t.1 t.2)) hp' hu' (A := fun t => A t.1) ha' pq
    exact Word.congr hh (fun t => congrArg code (compact.eq_2 ..).symm)
  have k := Num.const Γ 1
  have b := ((ha.count.add k).add
    (ha.count.mul (((Num.const Γ 2).mul ((hu.add k).add (hu.mul hu))).add k)))
  refine Word.iterate (v := v) z hm step b ?_
  intro i j _
  have len : (l i j).length ≤ (A i).names.length :=
    (compact_size _ _ _ _).trans_eq (A i).card
  exact (code_length (l i j)).trans
    (Nat.add_le_add (Nat.add_le_add_right len 1) (Nat.mul_le_mul_right _ len))

end GIE.Columns
