module

public import Isomorphism.LogSquared.FrameRAM.MultiplicityConvert

@[expose] public section

/-! # The leading matrix unit splits the actual multiplicity space -/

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

theorem tower : IsScalarTower (ZMod p) (K i) (corner K d Z i) :=
  IsScalarTower.of_algebraMap_smul fun a x => by
    rw [← ZMod.natCast_zmod_val a,map_natCast,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]

attribute [local instance] tower

def split : Summand p Z (corner K d Z i) where
  pull := (pick K d Z i 0).toZModLinearMap p
  push := (corner K d Z i).subtype.toZModLinearMap p
  back := fun v => Subtype.ext v.property

omit [∀ i, Algebra (ZMod p) (K i)] in
theorem scaled (a : K i) (z : Z) :
    (split (p := p) K d Z i).push (a • (split (p := p) K d Z i).pull z) =
      cell K d i 0 0 a • z := by
  change cell K d i 0 0 a • cell K d i 0 0 1 • z = _
  rw [← mul_smul,cell_mul,mul_one]

abbrev native {n : ℕ} (b : Basis (Fin n) (ZMod p) Z) :=
  (split (p := p) K d Z i).ordered b (K i)

end Multiplicity

end GI.LogSquared.FrameRAM
end
