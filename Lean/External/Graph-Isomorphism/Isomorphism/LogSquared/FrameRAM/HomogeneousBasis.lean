module

public import Isomorphism.LogSquared.FrameRAM.HomogeneousField
public import Isomorphism.LogSquared.FrameRAM.DifferenceImage
public import Isomorphism.LogSquared.FrameRAM.DifferenceShift

@[expose] public section

/-! # The singleton coefficient basis and homogeneous coordinates -/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.Auxiliary.SingleExponential.Linearization
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections Double.Base
namespace Homogeneous

variable {p n : ℕ} [Fact p.Prime] {W : Type} [AddCommGroup W] [Module (ZMod p) W]
    (b : Basis (Fin n) (ZMod p) W)

abbrev joined := productBasis b (prime p)

def scalar (p : ℕ) [Fact p.Prime] (W : Type) [AddCommGroup W] [Module (ZMod p) W] :
    Basis (Fin 1) (ZMod p) (Lifts.scalars (ZMod p) (W × ZMod p)) :=
  (prime p).map (Algebra.botEquiv (ZMod p)
    (RowEnd (ZMod p) (W × ZMod p))).symm.toLinearEquiv

theorem scalar_one (j : Fin 1) : scalar p W j = 1 := by
  rw [scalar,Basis.map_apply,prime,Basis.singleton_apply]
  exact map_one (Algebra.botEquiv (ZMod p) (RowEnd (ZMod p) (W × ZMod p))).symm

theorem detects (f : Lifts.scalars (ZMod p) (W × ZMod p))
    (v : W × ZMod p) :
    MulOpposite.op f • v = f.val.unop v := rfl

end Homogeneous

end GI.LogSquared.FrameRAM
end
