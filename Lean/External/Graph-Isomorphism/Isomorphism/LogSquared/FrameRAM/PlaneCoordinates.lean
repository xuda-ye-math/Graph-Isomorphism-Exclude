module

public import Isomorphism.LogSquared.FrameRAM.PlaneBasis
public import GIMachine.Quartic.Affine.Scalars.Entry

@[expose] public section

/-! # Read a field basis vector or a single field coordinate in prime coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Positions GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.ShortRead
namespace Plane
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}

variable (h : Read Γ d)
include h

theorem Read.basisVector {j : ∀ i, Fin (d i).width} (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (d i).put ((d i).basis (j i))) :=
  h.chart.vector (r := j) hj

theorem Read.coord {v : ∀ i, (d i).V} (hv : Word Γ (fun i => (d i).put (v i)))
    {j : ∀ i, Fin (d i).width} (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector (d i).b ((d i).basis.equivFun (v i) (j i))) :=
  h.chart.coefficient (r := j) (v := v) hv hj
end Plane

end Node

end GI.LogSquared.FrameRAM
end
