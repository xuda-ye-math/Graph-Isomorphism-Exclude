module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryCenter

@[expose] public section

/-! # Span the kernel algebra by at most one operator per image label -/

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

abbrev representative (x : s.f.ker) := (t.ρ.act x.val).toLinearMap

theorem span_operators :
    t.scalars.toSubmodule = Submodule.span t.d.F (Set.range t.representative) := by
  apply Algebra.adjoin_eq_span_of_subset
  intro T hT
  have hx : ∃ k : s.f.ker, ∃ c : t.d.Fˣ, T = (c : t.d.F) • t.representative k := by
    induction hT using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨k,rfl⟩ := hx
      exact ⟨k,1,by rw [Units.val_one,one_smul]⟩
    | one =>
      obtain ⟨c,hc⟩ := t.ρ.act_mul 1 1
      rw [one_mul] at hc
      refine ⟨1,c,LinearMap.ext fun v => ?_⟩
      obtain ⟨w,rfl⟩ := (t.ρ.act 1).surjective v
      exact hc w
    | mul x y _ _ a b =>
      obtain ⟨g,c,rfl⟩ := a
      obtain ⟨k,e,rfl⟩ := b
      obtain ⟨u,hu⟩ := t.ρ.act_mul k.val g.val
      refine ⟨k*g,c*e*u⁻¹,?_⟩
      apply LinearMap.ext
      intro v
      change (c : t.d.F) • t.ρ.act g.val ((e : t.d.F) • t.ρ.act k.val v) =
        ((↑(c*e*u⁻¹) : t.d.F)) • t.ρ.act (k.val*g.val) v
      rw [map_smul,hu,← mul_smul,← mul_smul,← Units.val_mul,← Units.val_mul,mul_assoc (c*e),inv_mul_cancel,mul_one]
  obtain ⟨k,c,rfl⟩ := hx
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
