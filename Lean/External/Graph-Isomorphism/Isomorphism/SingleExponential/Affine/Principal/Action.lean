module

public import Isomorphism.SingleExponential.Affine.Scalar
public import GIReduce.Vector.Affine.SingleExponential.Principal
public import Isomorphism.Quartic.Affine.Merged.Result
public import GIMachine.Quartic.Affine.Operators.Structure
public import GIMachine.Quartic.Affine.Annihilator.Result

@[expose] public section

/-!
# Action of retained letters on the operator basis

Paired sifting selects an element upstairs. The action on the
annihilator space is conjugation by its operator. Both factors of
the conjugation are computed in the displayed coordinates.
-/

noncomputable section
namespace GI.RAM.First.Quartic.Inflation.Affine.Merged

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra
open GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {C : ∀ a, (M a).LetterCover}
    (h : Data Γ u x) (view : ∀ a, Descent.View (M a) (u a))
    (hc : Principal.Covered Γ u C)

include h view hc

theorem operator_action (g : ∀ i, (C i).letters.Product)
    (s : ∀ i, Fin (M i).opData.dimension)
    (hg : Scan.Table Γ (fun i => letters (C i) (g i)))
    (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => Elimination.row (Coordinates.fromBasis (M i).opBasis).tests
      ((C i).action.act (g i) ((M i).opBasis (s i)))) := by
  let b := fun i => (M i).opBasis
  let T := fun i => b i (s i)
  let a := fun i => ((C i).lifts.pick (g i)).val
  let ρ := fun i => (M i).action
  let c := fun i => (M i).coords
  let f := fun i => (ρ i).element (a i)
  let t := fun i => (ρ i).element ((a i)⁻¹)
  have ht := Nonunit.basis_row (n := fun i => (M i).opData.dimension)
    (V := fun i => (M i).action.operators) b s h.prime h.opDimension hs
  have hp := pick view hc h.degree g (Word.congr hg (fun i =>
    congrArg (Codec.permutation _).put (letters_apply _ _)))
  have ha := (h.evaluate (fun i => (view i).faithful) a hp).1
  have hf := Operators.pack (p := p) (G := fun i => (M i).G) (V := fun i => (M i).V)
    ρ c f h.width ha
  have hi := Operators.inv_element (p := p) (G := fun i => (M i).G) (V := fun i => (M i).V)
    ρ c h.prime h.width h.basis a ha
  exact h.toBasis (fun i => f i * T i * t i)
    (h.opMul (fun i => f i * T i) t (h.opMul f T hf (h.fromBasis T ht)) hi)

end GI.RAM.First.Quartic.Inflation.Affine.Merged
