module

public import GIMachine.Quartic.Affine.Nonunit.Basis
public import GIMachine.Quartic.Affine.Radical.Coordinates
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Rows

@[expose] public section

/-!
# Structure constants of a visible algebra

The two finite loops run over ordered basis indices. Each product
contributes a row in the basis used by the regular representation.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit.Visible

open Module GI.FiniteAlgebra Formula Elimination Affine.Radical
open GI.RAM.First.Quartic.Inflation.Affine

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ a, Fact (p a).Prime]
    {A : α → Type} [∀ a, Ring (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    {b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (A a)} (h : Visible Γ b)

include h

theorem table_word : Word Γ (fun a => table (b a)) := by
  let l := fun a => List.finRange (n a)
  let k := fun a => (l a).length
  let j := fun z : Σ a, Fin (k a) => (l z.1).get z.2
  let m := fun z : Σ a, Fin (k a) => k z.1
  let v := fun a i u => values (basisTests (b a)) (b a i * b a u)
  have len : Num Γ k := h.size.congr fun _ => List.length_finRange.symm
  have hi : Num (Γ.bindFin k) (fun z => (j z).val) :=
    (Num.finIndex Γ k).congr fun z => by
      simp only [j,l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  have hj : Num ((Γ.bindFin k).bindFin m) (fun z => ((l z.1.1).get z.2).val) :=
    (Num.finIndex (Γ.bindFin k) m).congr fun z => by
      simp only [l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  have h₂ := (h.liftFin k).liftFin m
  have prod := h₂.mul (fun z => b z.1.1 (j z.1))
    (fun z => b z.1.1 ((l z.1.1).get z.2))
    (((h.liftFin k).entry j hi).liftFin m) (h₂.entry _ hj)
  have block := collect (Γ := Γ.bindFin k) (X := fun z => Fin (n z.1))
    Codec.nat.list (fun z => l z.1) (fun z => v z.1 (j z)) (len.liftFin k) prod
  exact collect (X := fun a => Fin (n a)) Codec.nat.list.list l
    (fun a i => (l a).map (v a i)) len block

end GI.RAM.Quartic.Nonunit.Visible
