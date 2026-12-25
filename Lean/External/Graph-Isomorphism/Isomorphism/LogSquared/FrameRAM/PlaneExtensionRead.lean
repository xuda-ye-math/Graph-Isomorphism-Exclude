module

public import Isomorphism.LogSquared.FrameRAM.PlaneExtension
public import Isomorphism.LogSquared.FrameRAM.PlaneGenerate
public import Isomorphism.LogSquared.CoordinateRAM.PointTowerPack

@[expose] public section

/-! # Prime-coordinate display of scalar extension -/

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
variable {p : ℕ} [Fact p.Prime] {d : Plane p} (e : d.Extension)

theorem coordinate (x : d.V) (j : Fin d.width) :
    e.axesE.repr (e.send x) j = e.embed (d.basis.equivFun x j) := by
  change (d.basis.baseChange e.E).repr ((1 : e.E) ⊗ₜ[d.F] x) j =
    algebraMap d.F e.E (d.basis.repr x j)
  rw [Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}
variable {e : ∀ i, (d i).Extension}

structure Visible (Γ : Formula.Context α) {d : ∀ i, Plane (p i)} (e : ∀ i, (d i).Extension) : Prop where
  orig : Plane.Read Γ d
  field : Nonunit.Visible Γ (fun i => (e i).b)
  change : BasisRAM.Map Γ (fun i => (d i).b) (fun i => (e i).b)
    (fun i => (e i).embed.toLinearMap)

variable (h : Visible Γ e)
include h
theorem Visible.pull {β : Type} {Δ : Formula.Context β} {f : β → α} (inc : Inclusion Γ Δ f) :
    Visible Δ (d := fun i => d (f i)) (fun i => e (f i)) :=
  ⟨h.orig.pull inc,h.field.weaken inc,h.change.weaken inc⟩

theorem Visible.space : Plane.Read Γ (fun i => (e i).space) := by
  exact ⟨⟨h.field.prime,h.orig.chart.size.mul h.field.size⟩,
    @LightRAM.AlgebraRound.fieldSpace α Γ p (fun i => (d i).width) (fun i => (e i).m) _
      (fun i => (e i).E) (fun i => (e i).W) _ _ _ (fun i => (e i).space.prime)
      (fun i => (e i).space.space) (fun i => (e i).space.law) _
      (fun i => (e i).axesE) h.field h.orig.chart.size⟩

theorem Visible.send (v : ∀ i, (d i).V) (hv : Word Γ (fun i => (d i).put (v i))) :
    Word Γ (fun i => (e i).space.put ((e i).send (v i))) := by
  apply TowerReduction.assemble (b := fun i => (e i).b)
    (fun i => (e i).axesE) h.field.size h.orig.chart.size
  intro β Δ f inc j hj
  have r := h.pull inc
  exact (r.change.apply _ (r.orig.coord (v := fun i => v (f i)) (hv.weaken inc)
    (j := j) hj)).congr (fun i =>
      congrArg (BasisRAM.vector (e (f i)).b) ((e (f i)).coordinate (v (f i)) (j i)).symm)

end Extension
end Plane

end Node

end GI.LogSquared.FrameRAM
end
