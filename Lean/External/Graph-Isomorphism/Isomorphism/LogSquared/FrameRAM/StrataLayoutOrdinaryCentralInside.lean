module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryCentralScalars
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryFieldSize

@[expose] public section

/-! # Compare the displayed algebra with the algebra over the original field -/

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

abbrev included := (t.scalars.restrictScalars (ZMod s.p)).map t.forget

theorem ops_le : t.fieldOps ≤ t.included := by
  apply t.centralList.ring_le
  intro u hu
  rcases List.mem_append.mp hu with he|he
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact ⟨_,t.scalars.algebraMap_mem (t.d.b j),rfl⟩
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
  have k : g ∈ s.f.ker := s.exact_rows.le (Subgroup.subset_closure hg)
  exact ⟨_,Algebra.subset_adjoin (Set.mem_range_self (f := t.representative) ⟨g,k⟩),rfl⟩

theorem obtainable (g : s.G) (hg : g ∈ s.f.ker) : t.matrixAt g ∈ t.fieldOps := by
  have one : t.matrixAt 1 ∈ t.fieldOps := by
    obtain ⟨c,hc⟩ := t.ρ.act_mul 1 1
    rw [one_mul] at hc
    have e : t.matrixAt 1 = t.constant ((c⁻¹ : t.d.Fˣ) : t.d.F) := by
      apply LinearMap.ext
      intro x
      obtain ⟨v,rfl⟩ := (t.ρ.act 1).surjective x
      change t.ρ.act 1 (t.ρ.act 1 v) = ((c⁻¹ : t.d.Fˣ) : t.d.F) • t.ρ.act 1 v
      have z := congrArg (fun w => ((c⁻¹ : t.d.Fˣ) : t.d.F) • w) (hc v)
      simpa only [Units.val_inv_eq_inv_val,inv_smul_smul₀ c.ne_zero] using z.symm
    exact e.symm ▸ t.has_scalars _
  have product (x y : s.G) (a : t.matrixAt x ∈ t.fieldOps) (b : t.matrixAt y ∈ t.fieldOps) :
      t.matrixAt (x*y) ∈ t.fieldOps := by
    obtain ⟨c,hc⟩ := t.ρ.act_mul x y
    have e : t.matrixAt (x*y) = t.constant c.val * (t.matrixAt y * t.matrixAt x) :=
      LinearMap.ext hc
    rw [e]
    exact t.fieldOps.mul_mem (t.has_scalars _) (t.fieldOps.mul_mem b a)
  rw [← s.exact_rows,listGroup] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact t.centralList.unit_mem (t.liftAt x) (List.mem_append_right _ (List.mem_map_of_mem hx))
  | one => exact one
  | mul x y _ _ a b => exact product x y a b
  | inv x _ a =>
    have b := t.centralList.reverse_mem (u := t.liftAt x) a
    obtain ⟨c,hc⟩ := t.ρ.act_mul x⁻¹ x
    rw [inv_mul_cancel] at hc
    have e : t.matrixAt x⁻¹ =
        (t.liftAt x).symm.toLinearMap * (t.constant ((c⁻¹ : t.d.Fˣ) : t.d.F) * t.matrixAt 1) := by
      apply LinearMap.ext
      intro v
      apply (t.ρ.act x).injective
      change t.ρ.act x (t.ρ.act x⁻¹ v) =
        t.ρ.act x ((t.ρ.act x).symm (((c⁻¹ : t.d.Fˣ) : t.d.F) • t.ρ.act 1 v))
      rw [LinearEquiv.apply_symm_apply]
      have z := congrArg (fun w => ((c⁻¹ : t.d.Fˣ) : t.d.F) • w) (hc v)
      simpa only [Units.val_inv_eq_inv_val,inv_smul_smul₀ c.ne_zero] using z.symm
    rw [e]
    exact t.fieldOps.mul_mem b (t.fieldOps.mul_mem (t.has_scalars _) one)

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
