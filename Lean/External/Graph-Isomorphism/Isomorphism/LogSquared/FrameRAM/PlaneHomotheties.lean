module

public import Isomorphism.LogSquared.FrameRAM.PlaneBasis
public import Isomorphism.LogSquared.FrameRAM.MovesSeries
public import Isomorphism.LogSquared.FrameRAM.MovesLists

@[expose] public section

/-! # A prime subspace closed under basis scalars is a field subspace -/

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
abbrev unitAt (j : Fin d.e) :=
  (LinearEquiv.smulOfNeZero d.F d.V (d.b j) (d.b.ne_zero j)).restrictScalars (ZMod p)
abbrev units := (List.finRange d.e).map d.unitAt

def enlarge (U : Submodule (ZMod p) d.V)
    (h : ∀ e ∈ d.units, U.map e.toLinearMap = U) : d.sub where
  carrier := U
  zero_mem' := U.zero_mem
  add_mem' := U.add_mem
  smul_mem' := by
    intro r x hx
    have e : r ∈ Submodule.span (ZMod p) (Set.range d.b) := d.b.span_eq.ge (Submodule.mem_top)
    change r • x ∈ U
    induction e using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j,rfl⟩ := ha
      exact (h (d.unitAt j) (List.mem_map_of_mem (List.mem_finRange j))).le ⟨x,hx,rfl⟩
    | zero => rw [zero_smul];exact U.zero_mem
    | add a b _ _ ha hb => rw [add_smul];exact U.add_mem ha hb
    | smul r a _ ha => rw [smul_assoc];exact U.smul_mem r ha

theorem unit_stable (U : d.sub) (e) (h : e ∈ d.units) :
    (U.restrictScalars (ZMod p)).map e.toLinearMap = U.restrictScalars (ZMod p) := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  apply Submodule.eq_of_le_of_finrank_eq _ ((d.unitAt j).finrank_map_eq _)
  rintro _ ⟨x,hx,rfl⟩
  exact U.smul_mem (d.b j) hx
end Plane

end Node

end GI.LogSquared.FrameRAM
end
