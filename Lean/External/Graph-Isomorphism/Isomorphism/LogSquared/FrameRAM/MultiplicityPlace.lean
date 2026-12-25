module

public import Isomorphism.LogSquared.FrameRAM.MultiplicityEntries

@[expose] public section

/-! # Insert a multiplicity vector into one column and annihilate every other block -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM GI.RAM.Quartic.Elimination
namespace Multiplicity

open Blocks.Motion
variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] (K : I → Type)
    [∀ i, Field (K i)] [∀ i, Algebra (ZMod p) (K i)] (d : I → ℕ) [∀ i, NeZero (d i)]
    (Z : Type) [AddCommGroup Z] [Module (ZMod p) Z] [Module (ProductRing K d) Z]
    (i : I)
attribute [local instance] tower
variable {n : ℕ} (b : Basis (Fin n) (ZMod p) Z)

def place (t : Fin (d i)) (x : corner K d Z i) := cell K d i t 0 1 • x.val

theorem placed (t : Fin (d i)) (x : corner K d Z i) :
    arrays K d Z b (place K d Z i t x) =
      Pi.single i (Blocks.place t (coord K d Z i b x)) := by
  funext j
  rw [place,arrays_smul,Blocks.Motion.cell]
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same,Matrix.transpose_single]
    have e : (arrays K d Z b x.val i).col 0 = coord K d Z i b x := by
      have hz : pick K d Z i 0 x.val = x := Subtype.ext x.property
      change coord K d Z i b (pick K d Z i 0 x.val) = _
      rw [hz]
    rw [← e,Blocks.place_col]
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,Matrix.transpose_zero,Matrix.mul_zero]

end Multiplicity

end GI.LogSquared.FrameRAM
end
