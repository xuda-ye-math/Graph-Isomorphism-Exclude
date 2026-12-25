module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryGap

@[expose] public section

/-! # Both the displacement and the target lie in the narrow space of differences -/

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

theorem difference {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {U X Y : Submodule F V} {T S : End F V} (a : Projects U X T) (b : Projects U Y S)
    (l : X ⊓ U = Y ⊓ U) (r : X ⊔ U = Y ⊔ U) :
    T - S ∈ Gap.space (Y ⊔ U) U (Y ⊓ U) := by
  have k : T - S ∈ window (Y ⊔ U) U := by
    intro v hv
    have z := U.sub_mem (b v hv).2 (a v (r.ge hv)).2
    rwa [sub_sub_sub_cancel_left] at z
  refine ⟨k,?_⟩
  intro v hv
  have hv' : v ∈ Y ⊔ U := (le_sup_right : U ≤ Y ⊔ U) hv
  have hb : T v ∈ X ⊓ U := ⟨(a v (r.ge hv')).1,(U.sub_mem_iff_right hv).mp (a v (r.ge hv')).2⟩
  rw [l] at hb
  exact ⟨Y.sub_mem hb.1 (b v hv').1,k v hv'⟩

variable {s : Session} (t : Ordinary s) (u : t.d.Flat)
variable (h : t.Stable u) (e : t.Fixed u)

abbrev changes := Gap.space (t.x.U ⊔ u.U) u.U (t.x.U ⊓ u.U)

include e in
theorem target_mem : (t.point u).y ∈ t.changes u :=
  difference (t.y.projects u) (t.x.projects u) (t.equal_edges u e).1.symm (t.equal_edges u e).2.symm

include h e in
theorem displacement (g : s.G) : (t.point u).f g ∈ t.changes u :=
  difference (t.moved u h g) (t.x.projects u)
    (by simpa only [t.cover.move_inf,h g] using t.lower u e g)
    (by simpa only [t.cover.move_sup,h g] using t.upper u e g)

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
