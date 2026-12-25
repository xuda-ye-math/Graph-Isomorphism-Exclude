module

public import Isomorphism.LogSquared.FrameRAM.PlaneCoordinates
public import Isomorphism.SingleExponential.Auxiliary.Basis.Maps

@[expose] public section

/-! # Read a scalar by evaluation at one nonzero basis vector -/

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
variable {p : ℕ} [Fact p.Prime] (d : Plane p)

variable (j : Fin d.n)

def evaluation : d.F →ₗ[ZMod p] d.V where
  toFun r := r • d.c j
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := smul_assoc _ _ _

theorem separates : Function.Injective (d.evaluation j) :=
  smul_left_injective d.F (d.c.ne_zero j)
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}

theorem Read.evaluation (h : Read Γ d) (j : ∀ i, Fin (d i).n)
    (hj : Num Γ (fun i => (j i).val)) :
    BasisRAM.Map Γ (fun i => (d i).b) (fun i => (d i).c)
      (fun i => (d i).evaluation (j i)) := by
  have b : Shown Γ (fun i => (d i).b) := ⟨h.base.prime,h.scalars.field.size⟩
  let n := fun i => (d i).e
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  refine ⟨b,h.base,b.collect _ _ ?_⟩
  exact h.scalars.act inc (fun z => (d z.1).b z.2) (fun z => (d z.1).c (j z.1))
    ((b.liftFin n).entry Sigma.snd (Num.finIndex Γ n)) ((h.base.entry j hj).liftFin _)
end Plane

end Node

end GI.LogSquared.FrameRAM
end
