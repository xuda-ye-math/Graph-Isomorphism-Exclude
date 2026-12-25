module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryFieldSize

@[expose] public section

/-! # Bound the extension using the mass of the central image -/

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

theorem scalar_degree (h : t.Reduced) : finrank t.d.F t.scalars ≤ s.M := by
  let φ := s.δ.subgroupMap s.f.ker
  have onto : Function.Surjective φ := s.δ.subgroupMap_surjective _
  let z := Function.surjInv onto
  let u := t.representative ∘ z
  let _ : Finite (s.f.ker.map s.δ) := Finite.of_surjective φ onto
  have sub : t.scalars.toSubmodule ≤ Submodule.span t.d.F (Set.range u) := by
    rw [t.span_operators]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    have he : s.δ k.val = s.δ (z (φ k)).val :=
      (congrArg Subtype.val (Function.surjInv_eq onto (φ k))).symm
    obtain ⟨c,hc⟩ := proportional s.δ t.ρ h he
    have e : t.representative k = (c : t.d.F) • u (φ k) := LinearMap.ext hc
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  have a := Submodule.finrank_mono sub
  have b := finrank_span_le_ncard (R := t.d.F) (Set.range u) (Set.finite_range u)
  exact a.trans (b.trans ((Nat.card_le_card_of_surjective (Set.rangeFactorization u) Set.rangeFactorization_surjective).trans s.layer.mass))

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
