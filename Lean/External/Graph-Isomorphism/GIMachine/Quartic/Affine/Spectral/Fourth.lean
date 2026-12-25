module

public import GIMachine.Quartic.Affine.Spectral.Residues
public import GIMachine.Quartic.Affine.Spectral.Equality
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Motion

@[expose] public section

/-!
# The two fourth-power operators and the motion test

All four powers, including the possible zeroth power, use the
listed ambient order. The final equality is the intertwining test on
the two projector matrices.
-/

noncomputable section

namespace GI.RAM.Quartic.Spectral

open Formula Module GI.FiniteAlgebra Elimination

open GI.Vector.Coordinates.Decompose.Effective
open First.Image
open First.Quartic.LabelScheme (bit_eq_num bit_forall)
open GI.Vector.Coordinates.Isotropic
open scoped Kronecker

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Algebra (ZMod (p i)) (F i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (F i)}
    {R : α → Type} {rs : ∀ i, List (R i)} {A B : ∀ i, Matrix (R i) (R i) (F i)}

variable (v : Nonunit.Visible Γ b) (n : Num Γ (fun i => (rs i).length))
    (ord : ∀ i, Listing (rs i))

theorem fourthLength (n : Num Γ (fun i => (rs i).length)) :
    Num Γ (fun i => (fourRows (rs i)).length) :=
  productLength (productLength n n) (productLength n n)

namespace Table

variable [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
include v n ord

theorem operator {z : α → Profile} (hz : Exponents Γ z) (ha : Table Γ b rs A) :
    Table Γ b (fun i => fourRows (rs i))
      (fun i => Spectrum.operator (rs i) (z i) (A i)) := by
  have l := tensor v n n (powers v n ord ha hz.a) (powers v n ord ha hz.b)
  have r := tensor v n n (powers v n ord ha hz.c) (powers v n ord ha hz.d)
  exact tensor v (productLength n n) (productLength n n) l r

theorem family {r : α → ℕ} [∀ i, Fact (r i).Prime] (hr : Num Γ r)
    {I : α → Type} (f : ∀ i, I i → Matrix (R i) (R i) (F i))
    (j : ∀ i, I i × I i)
    (hl : Table Γ b rs (fun i => f i (j i).1))
    (hu : Table Γ b rs (fun i => f i (j i).2)) :
    Table Γ b (fun i => fourRows (rs i))
      (fun i => Spectrum.family (rs i) (r i) (f i) (j i)) := by
  obtain ⟨x,y⟩ := plane hr
  have l := operator v n ord x hl
  have u := operator v n ord y hu
  apply Word.congr (mul v (fourthLength n) (fun i => (ord i).prod.prod) l u)
  intro i
  exact congrArg (encode (b i) (fourRows (rs i)))
    (Spectrum.tabulate_eq _ (ord i).prod.prod _).symm

theorem moves [∀ i, DecidableEq (F i)]
    {X Y : ∀ i, Matrix (Four (R i)) (Four (R i)) (F i)}
    (ha : Table Γ b rs A) (hx : Table Γ b (fun i => fourRows (rs i)) X)
    (hy : Table Γ b (fun i => fourRows (rs i)) Y) :
    Num Γ (fun i => bit ((GI.Vector.Coordinates.Decompose.Effective.moves
      (rs i) (A i) (X i) (Y i)).run arithmetic = true)) := by
  have q := tensor v n n ha ha
  have t := tensor v (productLength n n) (productLength n n) q q
  have m := fourthLength n
  have listed := fun i => (ord i).prod.prod
  have l := mul v m listed t hx
  have u := mul v m listed hy t
  apply (equal v m listed l u).congr
  intro i
  exact congrArg bit (propext (moves_run (ord i) (A i) (X i) (Y i)).symm)

end Table
end GI.RAM.Quartic.Spectral

