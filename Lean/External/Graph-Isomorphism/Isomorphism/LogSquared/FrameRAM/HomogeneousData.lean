module

public import Isomorphism.LogSquared.FrameRAM.HomogeneousStorage
public import Isomorphism.LogSquared.FrameRAM.HomogeneousView

@[expose] public section

/-! # Read and act on all fields of the homogeneous recursive request -/

noncomputable section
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

namespace Call
variable (a : Call)

variable {a : α → Call} (h : View Γ a)
include h

theorem View.data : Node.Data Γ (fun i => (a i).node) := by
  refine ⟨ground h.modulus,h.size.add (Num.const Γ 1),Num.const Γ 1,h.degree,h.seeds,
    h.first.congr fun i => (a i).stored _,h.last.congr fun i => (a i).stored _,?_,?_⟩
  · intro β Δ e inc g x hg hx
    have w : Word Δ (fun i => (a (e i)).encode (x i)) :=
      hx.congr fun i => ((a (e i)).stored (x i)).symm
    exact (h.motion inc g x hg w).congr fun i => (a (e i)).stored _
  · intro β Δ e inc j x hj hx
    exact hx.congr fun i =>
      congrArg (a (e i)).node.put ((a (e i)).identity (j i) (x i)).symm

end Call
end Homogeneous

end GI.LogSquared.FrameRAM
end
