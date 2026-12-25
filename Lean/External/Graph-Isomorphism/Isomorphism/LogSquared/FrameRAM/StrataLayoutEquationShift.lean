module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationOperatorField
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationOffsets

@[expose] public section

/-! # A nonidentity kernel matrix determines an affine origin modulo periods -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup GI.LogSquared.Wide.Wire GI.RadicalFree
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Equation
variable {s : Session} (d : Equation s)

attribute [local instance] finite

theorem period_change (a : d.Central) {g x : s.G} (he : s.δ g = s.δ x) :
    d.f g - d.f x ∈ d.offsets := by
  have ht : x⁻¹*g ∈ s.δ.ker :=
    MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,he,inv_mul_cancel])
  have m : x⁻¹*g ∈ d.periods := by
    refine ⟨s.layer.inside ht,(d.stationary _).mpr ?_⟩
    exact (a.agreement _ 1 ((MonoidHom.mem_ker.mp ht).trans (map_one s.δ).symm)).trans
      d.ρ.act_one_op
  refine ⟨_,m,?_⟩
  have z := GI.Vector.Affine.translated d.ρ d.f d.E.law _ d.quiet x m
  rw [mul_inv_cancel_left] at z
  exact eq_sub_of_add_eq (by rw [add_comm,← z])

variable (a : d.Central) (k : s.G) (hk : k ∈ s.f.ker)

abbrev difference : End (ZMod s.p) d.V := d.ρ.act k - LinearMap.id

include a hk
theorem invertible (ne : d.ρ.act k ≠ LinearMap.id) : Function.Injective (d.difference k) := by
  have b := d.representable (d.represented k hk)
  exact a.regular _ (d.scalars.sub_mem b d.scalars.one_mem) (sub_ne_zero.mpr ne)

theorem transfer (ne : d.ρ.act k ≠ LinearMap.id) (v : d.V)
    (hv : d.difference k v ∈ d.offsets) : v ∈ d.offsets := by
  let _ : Finite d.V := Module.finite_of_finite (ZMod s.p)
  let z : d.offsets → d.offsets := fun x => ⟨d.difference k x.val,
    d.offsets.sub_mem ((d.offset_stable k).le ⟨x.val,x.property,rfl⟩) x.property⟩
  have inj : Function.Injective z :=
    fun _ _ he => Subtype.ext (d.invertible a k hk ne (congrArg Subtype.val he))
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj ⟨_,hv⟩
  have eq : x.val = v := d.invertible a k hk ne (congrArg Subtype.val hx)
  exact eq ▸ x.property

theorem shift (ne : d.ρ.act k ≠ LinearMap.id) (v : d.V)
    (hv : d.difference k v = d.f k) (g : s.G) :
    d.f g - (d.ρ.act g v - v) ∈ d.offsets := by
  apply d.transfer a k hk ne
  have z := d.period_change a (g := g*k) (x := k*g) (by
    rw [map_mul,map_mul,s.layer.central k hk g])
  have he : d.ρ.act k (d.ρ.act g v) = d.ρ.act g (d.ρ.act k v) :=
    LinearMap.congr_fun (d.commute_ring a ⟨_,d.represented k hk⟩ g).symm v
  have law (x y : s.G) : d.f (x*y) = d.ρ.act y (d.f x) + d.f y := d.E.law _ _
  rw [law,law,← hv] at z
  change d.ρ.act k (d.f g - (d.ρ.act g v - v)) - (d.f g - (d.ρ.act g v - v)) ∈ _
  convert z using 1
  simp only [difference,LinearMap.sub_apply,LinearMap.id_apply,map_sub,he]
  abel
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
