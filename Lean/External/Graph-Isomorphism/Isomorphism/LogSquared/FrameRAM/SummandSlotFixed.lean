module

public import Isomorphism.LogSquared.FrameRAM.SummandSlotSearch
public import Isomorphism.LogSquared.CoordinateRAM.PointLockDual
public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixTest

@[expose] public section

/-! # Fixed vectors and forms use the forward matrix with opposite variance -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Slot
open ModelPlay GI.LogSquared.Positions

variable {T : Type} [Group T] {p w : ℕ} (D : Paired T p w)

theorem forwardMatrix (g : D.position) :
    D.action.act g⁻¹ = (D.model.cover.matrix (D.second g)).val.mulVecLin := by
  change (D.linear (D.second ((g⁻¹)⁻¹))).toLinearMap = _
  rw [inv_inv]
  rfl

theorem fixedVector (g : D.position) (v : D.space) :
    g ∈ D.action.vectors.stabilizer v ↔
      stable (D.model.cover.matrix (D.second g)).val v false := by
  rw [← Subgroup.inv_mem_iff]
  change D.action.act g⁻¹ v = v ↔ _
  rw [forwardMatrix]
  exact ⟨fun h k => congrFun h k,fun h => funext h⟩

theorem fixedForm (g : D.position) (v : D.space) :
    g ∈ (Movement.dual D.action).vectors.stabilizer (D.dual v) ↔
      stable (D.model.cover.matrix (D.second g)).val v true := by
  change (D.action.act g⁻¹).dualMap (D.dual v) = D.dual v ↔ _
  rw [forwardMatrix]
  exact CoordinatePlay.PointBoard.Letters.dualTest _ v

def transport {X Y : Type} (u : CoverTable X) (e : X ≃ Y) : CoverTable Y where
  rows := u.rows.map e
  all y := List.mem_map.mpr ⟨e.symm y,u.all _,e.apply_symm_apply y⟩
  unique := u.unique.map e.injective

theorem transported {X Y : Type} (u : CoverTable X) (e : X ≃ Y) (x : X) :
    Roster.rank (transport u e) (e x) = Roster.rank u x := by
  let j := (Roster.position u x).cast (List.length_map e).symm
  have k : (transport u e).rows.get j = e x := projected u e x
  exact (congrArg (Roster.rank (transport u e)) k.symm).trans (Roster.rank_at (transport u e) j)
end Slot

end Summand

end Node

end GI.LogSquared.FrameRAM
end
