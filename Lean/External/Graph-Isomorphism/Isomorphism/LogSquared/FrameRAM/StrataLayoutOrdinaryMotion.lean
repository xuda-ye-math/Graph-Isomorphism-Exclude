module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryRange
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryCheck
public import Isomorphism.LogSquared.FrameRAM.PlaneCoordinates

@[expose] public section

/-! # Transport a projective right action to the faithful range with its computed basis -/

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

abbrev Scalar := ∀ g ∈ s.f.ker, ∃ c : t.d.Fˣ, ∀ x, t.ρ.act g x = (c : t.d.F) • x

section
variable {F G V W : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] (a : ProjectiveRight F G V) (b : V ≃ₗ[F] W)

def exchange : ProjectiveRight F G W where
  act g := b.symm.trans ((a.act g).trans b)
  act_mul g h := by
    obtain ⟨c,hc⟩ := a.act_mul g h
    refine ⟨c,fun v => ?_⟩
    simp only [LinearEquiv.trans_apply,hc,map_smul,LinearEquiv.symm_apply_apply]

end

def action : ProjectiveRight t.d.F s.incl.range (Fin t.d.width → t.d.F) :=
  exchange (t.ρ.comap s.back) t.d.basis.equivFun

theorem acts (h : t.Scalar) (g : s.incl.range) (hg : g ∈ (s.a.next.comp s.incl.range.subtype).ker) :
    ∃ c : t.d.Fˣ, ∀ v, t.action.act g v = (c : t.d.F) • v := by
  have e : s.back g ∈ s.f.ker := by
    rw [MonoidHom.mem_ker,Session.f,MonoidHom.comp_apply,s.restore]
    exact hg
  obtain ⟨c,hc⟩ := h _ e
  refine ⟨c,fun v => ?_⟩
  simp only [action,exchange,ProjectiveRight.comap,LinearEquiv.trans_apply,hc,map_smul,LinearEquiv.apply_symm_apply]

theorem squares (g : s.incl.range) :
    (t.action.act g).toLinearMap.comp t.d.basis.equivFun.toLinearMap =
      t.d.basis.equivFun.toLinearMap.comp (t.ρ.act (s.back g)).toLinearMap := by
  ext1 x
  simp only [action,exchange,ProjectiveRight.comap,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
