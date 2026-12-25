module

public import Isomorphism.LogSquared.FrameRAM.MovesBlock
public import Isomorphism.LogSquared.FrameRAM.MovesBounds
public import Isomorphism.LogSquared.FrameRAM.PlanePush

@[expose] public section

/-! # Transfer the invariant-space lattice along the subspace inclusion -/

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
open GI.Service GI.RAM.ShortRead GI.RAM.Auxiliary.SingleExponential
open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
namespace Moves
open BasisRAM GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
variable {p : ℕ} [Fact p.Prime] {a : Moves p} (u : a.Space)

namespace Space
variable (X : Submodule (ZMod p) u.inside.V)

theorem covered : X.map u.U.subtype ≤ u.U := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem motion (e : a.V ≃ₗ[ZMod p] a.V) (he : e ∈ a.steps) :
    (X.map u.U.subtype).map e.toLinearMap =
      (X.map (u.restrict e he).toLinearMap).map u.U.subtype := by
  erw [← Submodule.map_comp,← Submodule.map_comp]
  rfl

theorem inherited : a.Keeps (X.map u.U.subtype) ↔ u.inside.Keeps X := by
  constructor
  · intro h e he
    obtain ⟨g,hg,rfl⟩ := List.mem_pmap.mp he
    apply Submodule.map_injective_of_injective u.U.subtype_injective
    exact (u.motion X g hg).symm.trans (h g hg)
  intro h g hg
  rw [u.motion X g hg]
  exact congrArg (Submodule.map u.U.subtype) (h _ (List.mem_pmap.mpr ⟨g,hg,rfl⟩))

def smaller (h : u.inside.cut ≠ []) : a.Space where
  U := u.inside.block.map u.U.subtype
  kept := (u.inherited _).mpr (u.inside.cut_strict h).1
  rows := u.inside.cut.map u.U.subtype
  spans := row_span_map _ _

theorem smaller_ne (h : u.inside.cut ≠ []) : (u.smaller h).U ≠ ⊥ := by
  intro e
  exact (u.inside.cut_strict h).2.1 (Submodule.map_injective_of_injective
    u.U.subtype_injective (e.trans (Submodule.map_bot _).symm))

theorem smaller_lt (h : u.inside.cut ≠ []) : (u.smaller h).U < u.U := by
  refine lt_of_le_of_ne (u.covered _) ?_
  intro e
  apply (u.inside.cut_strict h).2.2
  apply Submodule.map_injective_of_injective u.U.subtype_injective
  exact e.trans ((Submodule.map_top _).trans (Submodule.range_subtype _)).symm
end Space
end Moves

end Node

end GI.LogSquared.FrameRAM
end
