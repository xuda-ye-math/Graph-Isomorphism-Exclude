module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryOperator
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryFixedSides
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationSlice

@[expose] public section

/-! # The translated projection detects the exact subspace transporter -/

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
variable {s : Session} (t : Ordinary s) (u : t.d.Flat)
variable (h : t.Stable u) (e : t.Fixed u)

abbrev sides := t.x.join u
abbrev base := u.meet t.x
def errorSpace : (t.point u).Slice where
  U := (window (t.x.U ⊔ u.U) (t.x.U ⊓ u.U)).restrictScalars (ZMod s.p)
  stable := t.preserve (t.upper u e) (t.lower u e)
  rows := (t.sides u).candidates (t.base u)
  spans := (t.sides u).candidates_span (t.base u)

include h in
theorem moved (g : s.G) :
    Projects u.U (t.cover.move t.x.U g) (t.conjugation.act g (t.start u)) := by
  intro v hv
  have a : v ∈ t.cover.move (t.x.U ⊔ u.U) g := by rwa [t.cover.move_sup,h]
  obtain ⟨w,hw,rfl⟩ := a
  have c := t.x.projects u w hw
  have b : t.conjugation.act g (t.start u) (t.cover.act g w) = t.cover.act g (t.start u w) := by
    change t.ρ.conjugation.act g (t.start u) (t.ρ.act g w) = _
    rw [t.ρ.conjugation_apply,LinearEquiv.symm_apply_apply]
    rfl
  rw [b,← map_sub]
  exact ⟨⟨_,c.1,rfl⟩,(h g).le ⟨_,c.2,rfl⟩⟩

include h in
theorem exact_point : (t.errorSpace u e).up.fibre = t.hit := by
  ext g
  rw [Equation.Slice.up_iff]
  change (t.conjugation.act g (t.start u) - t.start u) - (t.finish u - t.start u) ∈
    window (t.x.U ⊔ u.U) (t.x.U ⊓ u.U) ↔ t.cover.move t.x.U g = t.y.U
  have l : t.cover.move t.x.U g ⊓ u.U = t.x.U ⊓ u.U := by
    simpa only [t.cover.move_inf,h g] using t.lower u e g
  have r : t.cover.move t.x.U g ⊔ u.U = t.x.U ⊔ u.U := by
    simpa only [t.cover.move_sup,h g] using t.upper u e g
  rw [sub_sub_sub_cancel_right,(t.moved u h g).equal_iff (t.y.projects u)
    (l.trans (t.equal_edges u e).1) (r.trans (t.equal_edges u e).2),l,r]

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
