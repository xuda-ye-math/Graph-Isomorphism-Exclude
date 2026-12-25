module

public import Isomorphism.LogSquared.FrameRAM.FactorField
public import Isomorphism.LogSquared.FrameRAM.Amount
public import Isomorphism.LogSquared.CoordinateRAM.CornerUnit

@[expose] public section

/-! # Read the matrix degree from the two prime dimensions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.SingleExponential.Operators.LabelOrder
open GI.Auxiliary.Residue
open Blocks.Motion
namespace Splitting

namespace Natural
variable {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {K V : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    [∀ i, FiniteDimensional (K i) (V i)] [∀ i, Nontrivial (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (End (K i) (V i))}
    (h : Nonunit.Visible Γ b)
include h

theorem dimension : Num Γ (fun i => finrank (K i) (V i)) := by
  have c := (Scalars.visible K h).size
  apply (Meter.root (Atom.Prime.divide h.size c)).congr
  intro i
  let z := ZMod (p i)
  let k := K i
  let v := V i
  let _ := Module.Finite.of_basis (Scalars.basis (K i) (b i))
  have hz := Module.finrank_mul_finrank z k (End k v)
  rw [finrank_linearMap,finrank_eq_card_basis (b i),Fintype.card_fin,
    finrank_eq_card_basis (Scalars.basis (K i) (b i)),Fintype.card_fin] at hz
  have hp := Module.finrank_pos (R := z) (M := k)
  rw [finrank_eq_card_basis (Scalars.basis (K i) (b i)),Fintype.card_fin] at hp
  exact (congrArg (fun m => Nat.sqrt (m / (centralRows (b i) (b i)).length)) hz.symm).trans
    (by rw [Nat.mul_div_cancel_left _ hp,Nat.sqrt_eq])

end Natural
end Splitting

end GI.LogSquared.FrameRAM
end
