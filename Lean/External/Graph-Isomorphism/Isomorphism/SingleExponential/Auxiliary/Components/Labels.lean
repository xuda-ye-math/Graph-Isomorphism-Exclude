module

public import GIMachine.Auxiliary.SingleExponential.Components.Addresses
public import Isomorphism.SingleExponential.Auxiliary.Components.Project
public import Isomorphism.SingleExponential.Auxiliary.Operators.Labels
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Reading the addresses of all rectangles

The two basis inclusions provide the multiplication tables of the
coefficient algebras. Split their centers and transport each result
back to ambient coordinates before forming the Cartesian product.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM
open GI.Auxiliary.SingleExponential.Operators

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, Finite (W i)]

namespace View

variable (h : View Γ q)
include h

omit [∀ i, Finite (W i)] in
theorem firstRing : Nonunit.Visible Γ (fun i => (q i).aBasis.2) :=
  restricted h.algebra (fun i => (q i).P.coeff.val) (fun _ => Subtype.val_injective) h.first

omit [∀ i, Finite (W i)] in
theorem secondRing : Nonunit.Visible Γ (fun i => (q i).bBasis.2) :=
  restricted h.algebra (fun i => (q i).R.coeff.val) (fun _ => Subtype.val_injective) h.second

theorem rightLabels :
    Word Γ (fun i => matrix (q i).aBasis.2 ((q i).rightLabels.map Subtype.val)) :=
  centralLabels h.firstRing

theorem leftLabels :
    Word Γ (fun i => matrix (q i).bBasis.2 ((q i).leftLabels.map Subtype.val)) :=
  centralLabels h.secondRing

theorem leftCount : Num Γ (fun i => (q i).leftLabels.length) :=
  (Elimination.count h.leftLabels).congr fun _ => List.length_map _

theorem rightCount : Num Γ (fun i => (q i).rightLabels.length) :=
  (Elimination.count h.rightLabels).congr fun _ => List.length_map _

theorem total : Num Γ (fun i => (q i).total) := h.leftCount.mul h.rightCount

omit [∀ i, Finite (W i)] in
theorem pair (l : ∀ i, List (q i).R.Center) (r : ∀ i, List (q i).P.Center)
    (hl : Word Γ (fun i => matrix (q i).bBasis.2 ((l i).map Subtype.val)))
    (hr : Word Γ (fun i => matrix (q i).aBasis.2 ((r i).map Subtype.val)))
    (a : ∀ i, Fin (l i).length) (b : ∀ i, Fin (r i).length)
    (hd : Num Γ (fun i => (a i).val)) (hm : Num Γ (fun i => (b i).val)) :
    Marked Γ q (fun i => ((l i).get (a i),(r i).get (b i))) := by
  have u := h.second.source.image (l := l) (fun _ => Subtype.val) hl a hd
  have v := h.first.source.image (l := r) (fun _ => Subtype.val) hr b hm
  exact ⟨h.second.apply _ u,h.first.apply _ v⟩

omit h in
theorem split {α : Type} {Γ : Context α} {m n : α → ℕ} (j : ∀ i, Fin (m i * n i))
    (hn : Num Γ n) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (j i).divNat.val) ∧ Num Γ (fun i => (j i).modNat.val) := by
  have hd := Atom.Prime.divide hj hn
  exact ⟨hd,(hj.sub (hn.mul hd)).congr fun i => Nat.mod_eq_sub_mul_div.symm⟩

theorem atSlot (j : ∀ i, (q i).Slot) (hj : Num Γ (fun i => (j i).val)) :
    Marked Γ q (fun i => (q i).atSlot (j i)) := by
  obtain ⟨hd,hm⟩ := split (m := fun i => (q i).leftLabels.length) j h.rightCount hj
  exact h.pair _ _ h.leftLabels h.rightLabels (fun i => (j i).divNat) (fun i => (j i).modNat) hd hm

end View
end GI.RAM.Auxiliary.SingleExponential.Components
