module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryCentralInside

@[expose] public section

/-! # Faithfully realize the scalar algebra on prime coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
namespace Ordinary

variable {s : Session} (t : Ordinary s)

theorem positive_space (r : t.Live) : Nontrivial t.d.V := by
  have hn : 0 < finrank t.d.F t.x.U := r.1
  exact Module.nontrivial_of_finrank_pos (hn.trans_le t.x.U.finrank_le)

theorem kernel_field (r : t.Live) (h : t.Central) : IsField t.fieldOps := by
  let _ : Nontrivial t.centralList.V := t.positive_space r
  refine t.centralList.isField ?_ ?_
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := t.ops_le hx
    obtain ⟨b,hb,rfl⟩ := t.ops_le hy
    rw [← map_mul,← map_mul]
    apply congrArg t.forget
    apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute (show b ∈ t.scalars from hb)
    rintro _ ⟨g,rfl⟩
    exact (t.commutes h.toCommuting a ha g.val).symm
  intro x hx
  obtain ⟨a,ha,rfl⟩ := t.ops_le hx
  intro ne
  exact h.regular a ha (fun eq => ne (eq ▸ map_zero t.forget))

def embed : t.d.F →ₐ[ZMod s.p] t.fieldOps :=
  t.constant.codRestrict _ t.has_scalars

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
