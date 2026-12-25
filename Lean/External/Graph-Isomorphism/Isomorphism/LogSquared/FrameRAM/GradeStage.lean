module

public import Isomorphism.LogSquared.FrameRAM.GradeRun
public import GIReduce.LogSquared.Positions.BlockRowProgram

@[expose] public section

/-! # Realize the abstract Jacobson filtration in the original prime coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

namespace Sheet
attribute [local instance] subModule subTower slotModule slotTower
open BasisRAM
attribute [local instance] slotAlg

variable {b : Sheet} (x : b.Mark) (s : List b.group) (hs : listGroup s = locker x)

attribute [local instance] oppositeRing oppositeGroup oppositeAlg
abbrev opModule : Module (corner x)ᵐᵒᵖ b.U :=
  inferInstanceAs (Module (localRing x)ᵐᵒᵖ b.U)
attribute [local instance] opModule
abbrev opScalars : Module b.node.Z (corner x)ᵐᵒᵖ := (oppositeAlg x).toModule
attribute [local instance] opScalars
abbrev opTower : @IsScalarTower b.node.Z (corner x)ᵐᵒᵖ b.U
    (opScalars x).toSMul (opModule x).toSMul b.subModule.toSMul :=
  Blocks.Operators.tower (localRing x)
attribute [local instance] opTower

abbrev stageRows := Powers.level (jac x s hs) b.subPrime

theorem stageRows_span (j : ℕ) :
    rowSpan b.node.Z (stageRows x s hs j) =
      (Blocks.stage (corner x)ᵐᵒᵖ b.U j).restrictScalars b.node.Z :=
  Powers.level_span (jac x s hs) b.subPrime (jac_span x s hs) j

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
