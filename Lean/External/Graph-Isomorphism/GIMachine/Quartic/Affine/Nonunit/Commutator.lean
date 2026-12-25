module

public import GIMachine.Quartic.Affine.Nonunit.Embedding
public import GIMachine.Quartic.Affine.Operators.Flat
public import GIReduce.Algebra.Finite.Centralizer

@[expose] public section

/-!
# Ordered commutator tests

The test order is generator first, then basis coordinate. We first
compute the commutators as rows and then concatenate their coordinates.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra Formula Elimination

section

variable {p n t : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    (b : Basis (Fin n) (ZMod p) A) (g : Fin t → A)

def checks : List (A →ₗ[ZMod p] ZMod p) :=
  ((List.finRange t) ×ˢ (List.finRange n)).map fun z =>
    (b.coord z.2).comp (commutatorMap (ZMod p) (g z.1))

theorem tests_checks : tests (checks b g) = centralTests b g := by
  rw [tests,checks,List.map_map]
  rfl

theorem checked (x : A) : row (checks b g) x =
    Coeff.vector ((List.finRange t) ×ˢ (List.finRange n))
      (fun z => b.coord z.2 (g z.1 * x - x * g z.1)) := by
  rw [row,values,checks,List.map_map]
  rfl

end

namespace Visible

variable {α : Type} {Γ : Context α} {p n t : α → ℕ} [∀ a, Fact (p a).Prime]
    {A : α → Type} [∀ a, Ring (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    {b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (A a)}
    (h : Visible Γ b) (g : ∀ a, Fin (t a) → A a)
    (hg : Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests
      ((List.finRange (t a)).map (g a))))
include h hg

theorem commutators (x : ∀ a, A a)
    (hx : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a))) :
    Word Γ (fun a => row (checks (b a) (g a)) (x a)) := by
  let xs := fun a => List.finRange (t a)
  let cs := fun a => List.finRange (n a)
  let k := fun a => (xs a).length
  let f := fun a i j => (b a).coord j (g a i * x a - x a * g a i)
  have hk : Num Γ k := (count hg).congr fun a => List.length_map (g a)
  have hc : Num Γ (fun a => (cs a).length) := h.size.congr fun _ => List.length_finRange.symm
  apply (Operators.flatten xs cs f hc ?_).congr
  · exact fun _ => (checked ..).symm
  apply Coeff.write_matrix hk
  let y := fun z : Σ a, Fin (k a) => g z.1 ((xs z.1).get z.2)
  have hy : Word (Γ.bindFin k) (fun z => row (Coordinates.fromBasis (b z.1)).tests (y z)) := by
    let i := fun z : Σ a, Fin (k a) =>
      Fin.cast (List.length_map (f := g z.1) (as := xs z.1)).symm z.2
    apply (row_at (h.width.liftFin k) (hg.liftFin k) (i := i) (Num.finIndex Γ k)).congr
    intro z
    simp only [y,i,xs,List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  have h' := h.liftFin k
  have h₁ := h'.mul y (fun z => x z.1) hy (hx.liftFin k)
  have h₂ := h'.mul (fun z => x z.1) y (hx.liftFin k) hy
  apply (sub_row h'.prime h₁ h₂).congr
  intro z
  rw [row,values,Coordinates.fromBasis]
  simp only [List.map_map]
  rfl

end Visible
end GI.RAM.Quartic.Nonunit
