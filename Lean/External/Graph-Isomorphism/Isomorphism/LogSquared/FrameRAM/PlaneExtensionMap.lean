module

public import Isomorphism.LogSquared.FrameRAM.PlaneExtensionRead
public import Isomorphism.LogSquared.FrameRAM.PlaneExtensionFlat

@[expose] public section

/-! # Prime inclusion matrix and displayed extension of each subspace -/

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
namespace Extension
open scoped TensorProduct
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}
variable {e : ∀ i, (d i).Extension}
variable (h : Visible Γ e)
include h

theorem Visible.inclusion : BasisRAM.Map Γ (fun i => (d i).c) (fun i => (e i).space.c)
    (fun i => (e i).send) := by
  refine ⟨h.orig.base,h.space.base,h.orig.base.collect _ _ ?_⟩
  let n := fun i => (d i).n
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact (h.pull inc).send (fun z => (d z.1).c z.2)
    ((h.orig.base.liftFin n).entry Sigma.snd (Num.finIndex _ n))

theorem Visible.flat {u : ∀ i, (d i).Flat} (hU : Display Γ u) :
    Display Γ (d := fun i => (e i).space) (fun i => (e i).flat (u i)) :=
  h.space.generate _ _ (fun i => (e i).rows (u i)) (h.inclusion.pushRows _ hU.rows)

end Extension
end Plane

end Node

end GI.LogSquared.FrameRAM
end
