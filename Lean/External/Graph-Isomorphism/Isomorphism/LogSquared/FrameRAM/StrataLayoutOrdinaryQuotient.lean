module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinarySeriesRead
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryFinish

@[expose] public section

/-! # Square the little diagram of quotient maps along the stable series -/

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
open Blocks.Sections

section
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {L R X Y : Submodule F V}
theorem higher (l : L ≤ R) :
    X.map L.mkQ ⊔ R.map L.mkQ = Y.map L.mkQ ⊔ R.map L.mkQ ↔ X ⊔ R = Y ⊔ R := by
  rw [← Submodule.map_sup,← Submodule.map_sup]
  exact recover (l.trans le_sup_right) (l.trans le_sup_right)

variable [FiniteDimensional F V]

theorem double_dim (l : L ≤ R) :
    finrank F ((V ⧸ L) ⧸ R.map L.mkQ) = finrank F (V ⧸ R) := by
  have t := (R.map L.mkQ).finrank_quotient_add_finrank
  have e := Cut.rank_split R L
  rw [inf_eq_right.mpr l] at e
  have a := L.finrank_quotient_add_finrank
  have b := R.finrank_quotient_add_finrank
  omega

theorem double_rank (l : L ≤ R) :
    finrank F ((X.map L.mkQ).map (R.map L.mkQ).mkQ) = finrank F (X.map R.mkQ) := by
  have r := Cut.rank_split (X.map L.mkQ) (R.map L.mkQ)
  have h := (project l).domRestrict (X.map L.mkQ) |>.finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,← Submodule.map_comp] at h
  have he : (project l).comp L.mkQ = R.mkQ := rfl
  rw [he] at h
  rw [LinearMap.ker_domRestrict,project_kernel] at h
  have q : (R.map L.mkQ).comap (X.map L.mkQ).subtype =
      (X.map L.mkQ ⊓ R.map L.mkQ).submoduleOf (X.map L.mkQ) := by
    ext x
    exact ⟨fun hx => ⟨x.property,hx⟩,fun hx => hx.2⟩
  rw [q,inner_dim F inf_le_left] at h
  exact Nat.add_right_cancel (r.trans h.symm)
end

variable {s : Session} (t : Ordinary s) (j : ℕ)

abbrev stage := t.above (t.component j) (t.retained j)
abbrev face := (t.component j).image (t.component (j+1))
theorem fixed_face : (t.stage j).Stable (t.face j) := by
  intro g
  change (t.cover.quotient (t.retained j)).move
    ((t.component (j+1)).U.map (t.component j).U.mkQ) g = _
  rw [t.cover.quotient_move,t.retained (j+1) g]
  rfl

abbrev factor := (t.stage j).below (t.face j) (t.fixed_face j)
abbrev slack := (t.stage j).gap (t.face j)

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
