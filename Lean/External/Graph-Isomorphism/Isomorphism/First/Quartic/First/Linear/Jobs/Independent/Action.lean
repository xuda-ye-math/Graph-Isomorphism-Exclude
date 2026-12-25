module

public import GIMachine.Quartic.Affine.Scalars.Implementation

@[expose] public section

/-!
# Conjugating an ordered block of endomorphisms

Read the faithful permutation of the letter and compute its inverse.
The two evaluations on the given spanning vectors give the left and
right multipliers of the conjugation operator. Each input row is then
transformed in place in the list order of the source algebra.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic Module

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)]
    {N : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (N i).G →* Perm (m i)} {x : ∀ i, Job (N i)}
    (h : Data Γ u x) (hu : ∀ i, Function.Injective (u i))
    (g : ∀ i, (N i).G) (hg : Scan.Table Γ (fun i => u i (g i)))

include h hu hg

theorem letterEnd : Word Γ (fun i => Elimination.row (N i).coords.endomorphisms.tests
    ((N i).action.act (g i))) :=
  h.endPack (fun i => (N i).action.act (g i)) (h.evaluate hu g hg).1

set_option maxHeartbeats 1600000 in
theorem conjugateRows (l : ∀ i, List (End (ZMod (p i)) (N i).V))
    (hl : Word Γ (fun i => Elimination.rows (N i).coords.endomorphisms.tests (l i))) :
    Word Γ (fun i => Elimination.rows (N i).coords.endomorphisms.tests
      ((l i).map ((N i).action.onEnd.act (g i)))) := by
  have inv : Scan.Table Γ (fun i => u i (g i)⁻¹) := by
    apply Word.congr (hg.inv h.degree)
    intro i
    simp only [map_inv]
  have pos := h.letterEnd hu g hg
  have neg := h.letterEnd hu (fun i => (g i)⁻¹) inv
  let n := fun i => (l i).length
  let a := fun j : Σ i, Fin (n i) => (N j.1).action.act (g j.1)
  let b := fun j : Σ i, Fin (n i) => (N j.1).action.act (g j.1)⁻¹
  let t := fun j : Σ i, Fin (n i) => (l j.1).get j.2
  have k := h.liftFin n
  have left := k.endMul a t (pos.liftFin n)
    (Elimination.all_rows (p := p) (V := fun i => End (ZMod (p i)) (N i).V)
      (cs := fun i => (N i).coords.endomorphisms.tests) (xs := l) h.endWidth hl)
  have full := k.endMul (fun j => a j * t j) b left (neg.liftFin n)
  exact Elimination.map_rows (l := l) (cs := fun i => (N i).coords.endomorphisms.tests)
    (fun i => (N i).action.onEnd.act (g i)) (Elimination.count hl) full

end GI.RAM.First.Quartic.Inflation.Affine.Data
