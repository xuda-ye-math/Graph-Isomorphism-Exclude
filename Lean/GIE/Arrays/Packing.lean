module

public import GIE.Arrays.Index

@[expose] public section

/-! # No collisions between nested fields -/

noncomputable section
namespace GIE.Arrays

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}

theorem pair_equal {x y z w : Bits} : pair x y = pair z w ↔ x = z ∧ y = w := by
  refine ⟨fun e => ?_,by rintro ⟨rfl,rfl⟩; rfl⟩
  simp only [pair,frame,List.append_assoc] at e
  have p := congrArg Codec.nat.read e
  simp only [Codec.read_put,Option.some.injEq,Prod.mk.injEq] at p
  have s := congrArg (List.take x.length) p.2
  have g : x = z := by
    rw [List.take_left,p.1,List.take_left] at s
    exact s
  subst z
  exact ⟨rfl,List.append_cancel_left p.2⟩

theorem binary_injective : Function.Injective binary := by
  intro P Q h
  have g : bit P = bit Q := Codec.nat.injective h
  exact propext ((bit_eq P).symm.trans (by rw [g,bit_eq]))

end GIE.Arrays
