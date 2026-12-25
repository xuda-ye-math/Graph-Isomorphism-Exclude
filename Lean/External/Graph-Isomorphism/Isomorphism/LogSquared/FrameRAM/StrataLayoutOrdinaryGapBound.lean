module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryGap
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinarySectionPrice

@[expose] public section

/-! # Measure the image by rank-nullity on the restricted operator space -/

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

namespace Gap
variable {p : ℕ} [Fact p.Prime] (d : Plane p) (X U : d.sub)

abbrev source := space (X ⊔ U) U (X ⊓ U)
abbrev primeSource := (source d X U).restrictScalars (ZMod p)
abbrev W := (window (X ⊔ U) (X ⊓ U)).restrictScalars (ZMod p)
abbrev target := rows (X ⊔ U) U →ₗ[d.F] ↥(cols U (X ⊓ U))

theorem dimensions : finrank (ZMod p) (target d X U) =
    d.e * (finrank d.F (X.map U.mkQ) * (finrank d.F U - finrank d.F (X ⊓ U : d.sub))) := by
  have hc : finrank d.F (cols U (X ⊓ U)) = finrank d.F U - finrank d.F (X ⊓ U : d.sub) := by
    have q := Cut.rank_split U (X ⊓ U)
    rw [inf_eq_right.mpr inf_le_right] at q
    exact Nat.eq_sub_of_add_eq q
  rw [← Module.finrank_mul_finrank (ZMod p) d.F (target d X U),d.degree]
  exact congrArg (d.e * ·) ((finrank_linearMap d.F d.F (rows (X ⊔ U) U) (cols U (X ⊓ U))).trans
    (congrArg₂ Nat.mul (Cut.sum_dimension X U) hc))

theorem size : finrank (ZMod p) ((primeSource d X U).map (W d X U).mkQ) ≤
    finrank (ZMod p) (target d X U) := by
  let a : ↥(primeSource d X U) →ₗ[ZMod p] (target d X U) := (sample (X ⊔ U) U (X ⊓ U)).restrictScalars (ZMod p)
  let b : ↥(primeSource d X U) →ₗ[ZMod p] _ := (W d X U).mkQ.domRestrict (primeSource d X U)
  have k : a.ker ≤ b.ker := by
    intro T hT
    exact (Submodule.Quotient.mk_eq_zero _).mpr (vanishes _ _ _ T hT)
  have fa := LinearMap.finrank_range_add_finrank_ker (K := ZMod p) (V := ↥(primeSource d X U))
    (V₂ := target d X U) a
  have fb := LinearMap.finrank_range_add_finrank_ker (K := ZMod p) (V := ↥(primeSource d X U)) b
  have c := Submodule.finrank_mono k
  have j : finrank (ZMod p) a.range ≤ finrank (ZMod p) (target d X U) :=
    Submodule.finrank_le _
  rw [← LinearMap.range_domRestrict]
  change finrank (ZMod p) b.range ≤ _
  exact (Nat.le_of_add_le_add_right (fb.le.trans (fa.ge.trans
    (Nat.add_le_add_left c _)))).trans j

end Gap

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
