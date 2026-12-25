module

public import Isomorphism.LogSquared.FrameRAM.AlignReply

@[expose] public section

/-! # Read an alignment as an invertible linear map over the prime field -/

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
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

open GI.RAM.Auxiliary.SingleExponential.BasisRAM

abbrev movement (v : Node) (g : v.H) (u : v.Cˣ) :=
  (v.v.q.task.move g u).restrictScalars v.Z

variable (g : ∀ i, (a i).H) (u : ∀ i, (a i).Cˣ)
    (hg : Scan.Table Γ (fun i => (a i).act (g i)))
    (hu : Word Γ (fun i => vector (a i).scalarBasis (u i).val))
include hg hu

theorem Data.movementMap (h : Data Γ a) :
    BasisRAM.Map Γ (fun i => (a i).native) (fun i => (a i).native)
      (fun i => ((a i).movement (g i) (u i)).toLinearMap) := by
  refine ⟨h.target,h.target,?_⟩
  let n := fun i => (a i).B.n * (a i).B.e
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply h.target.collect (fun i => (a i).native)
    (fun i => ((a i).movement (g i) (u i)).toLinearMap)
  have w := h.move inc (fun z => g z.1) (fun z => (a z.1).native z.2)
    (hg.liftFin n) ((h.target.liftFin n).entry Sigma.snd (Num.finIndex Γ n))
  exact (h.pull inc).actValue (fun z => (u z.1).val)
    (fun z => (a z.1).operator (g z.1) ((a z.1).native z.2)) (hu.liftFin n) w

theorem Data.shiftTarget (h : Data Γ a) :
    Word Γ (fun i => (a i).put (((a i).movement (g i) (u i)).symm (a i).right)) := by
  apply (h.movementMap g u hg hu).back
    (fun i => ((a i).movement (g i) (u i)).injective)
    (fun i => ((a i).movement (g i) (u i)).symm (a i).right)
  exact h.right.congr fun i => congrArg (a i).put
    (((a i).movement (g i) (u i)).apply_symm_apply _).symm

end Node

end GI.LogSquared.FrameRAM
end
