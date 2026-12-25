module

public import Isomorphism.LogSquared.FrameRAM.AdjustRead

@[expose] public section

/-! # Identify the two scans by an equality of indexed test masks -/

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

namespace Reduction
variable {p n : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    [Finite A] (b : Basis (Fin n) (ZMod p) A)

attribute [local instance] finiteResidue
variable {G : Type} [Group G] {N : Subgroup G} [N.Normal] {σ : G → A ≃+* A}
    (H : Law σ N) {j k : Index (reducedBasis b)} {g : G}


structure Mask where
  width : ℕ
  zero : Fin width → Fin width → Prop

def before (j : Index (reducedBasis b)) (x : A) : Mask :=
  ⟨(plan b).degree j,fun r s => project (plan b).grid x j r s = 0⟩

def after (j : Index (reducedBasis b)) (x : A) : Mask :=
  ⟨(presentation b H).d (slot b H j),
    fun r s => project (presentation b H).chart x (slot b H j) r s = 0⟩

theorem mask_eq (j : Index (reducedBasis b)) (x : A) :
    after b H j x = before b j x := by
  dsimp +instances only [after,before,slot,presentation,FieldAction.install]
  rfl

def Mask.Read (Γ : Formula.Context α) (m : α → Mask) :=
  Num ((Γ.bindFin (fun i => (m i).width)).bindFin (fun z => (m z.1).width))
    (fun z => bit ((m z.1.1).zero z.1.2 z.2))

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end
