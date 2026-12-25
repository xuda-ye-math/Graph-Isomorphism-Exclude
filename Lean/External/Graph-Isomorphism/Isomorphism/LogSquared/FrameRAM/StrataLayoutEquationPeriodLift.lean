module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationOffsets
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationLift

@[expose] public section

/-! # Lift the entire coset using the additive period subgroup -/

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
open GI.Vector.Affine
variable {s : Session} {d : Equation s}
variable (d : Equation s) (l : List s.G) (hl : listGroup l = d.periods)

abbrev periodAction := Pullback.numbered (s.old.comp d.periods.subtype)
  (s.faithful.comp d.periods.subtype_injective)
abbrev periodSeeds := asMembers d.periods l hl
abbrev periodLift : d.V → Option (GeneratorCoset d.periods) := additiveFiber (BasisRAM.axes d.b) d.periodAction.D.ρ d.periodAction.D.points
  (d.periodSeeds l hl) (fun x => d.f x.val)

theorem period_exact (v : d.V) :
    answers ((d.periodLift l hl) v) = {g : d.periods | d.f g.val = v} := by
  refine additiveFiber_exact _ d.periodAction.D.ρ d.periodAction.D.points (d.periodSeeds l hl)
    (fun x : d.periods => d.f x.val) v d.periodAction.D.faithful d.periodAction.D.covers
    (asMembers_generated _ _ _) ?_
  intro g t
  exact translated d.ρ d.f d.E.law _ d.quiet g.val t.property

theorem available (v : d.V) (hv : v ∈ d.offsets) :
    ∃ b, (d.periodLift l hl) v = some b ∧ d.f b.rep.val = v ∧
      ∀ n : d.periods, n ∈ listGroup b.generators ↔ d.f n.val = 0 := by
  have z := d.period_exact l hl v
  cases hb : (d.periodLift l hl) v with
  | none =>
    obtain ⟨n,hn,he⟩ := hv
    have t : (⟨n,hn⟩ : d.periods) ∈ answers ((d.periodLift l hl) v) := z.symm ▸ he
    rw [hb] at t
    exact False.elim t
  | some b =>
    rw [hb] at z
    have e : d.f b.rep.val = v := by
      change b.rep ∈ {g : d.periods | d.f g.val = v}
      rw [← z]
      change b.rep * b.rep⁻¹ ∈ listGroup b.generators
      rw [mul_inv_cancel]
      exact Subgroup.one_mem _
    refine ⟨b,rfl,e,fun n => ?_⟩
    have k := Set.ext_iff.mp z (n*b.rep)
    change n * b.rep * b.rep⁻¹ ∈ listGroup b.generators ↔ d.f (n.val*b.rep.val) = v at k
    rwa [mul_inv_cancel_right,translated d.ρ d.f d.E.law _ d.quiet _ b.rep.property,e,add_eq_right] at k

abbrev restored := GI.Vector.Affine.Correction.full d.f s.seeds.entries (d.periodLift l hl) d.y

theorem restored_exact (all : ∀ g, d.f g ∈ d.offsets)
    (target : d.y ∈ d.offsets) : answers (d.restored l hl) = d.fibre := by
  have hc (g : s.G) : d.f (GI.Vector.Affine.Correction.correction d.f (d.periodLift l hl) g).val = -d.f g := by
    obtain ⟨b,hb,he,_⟩ := d.available l hl _ ((d.offsets).neg_mem (all g))
    rw [GI.Vector.Affine.Correction.correction,hb]
    exact he
  obtain ⟨b,hb,he,hk⟩ := d.available l hl d.y target
  rw [restored,GI.Vector.Affine.Correction.full,hb,Option.map_some]
  ext g
  change g * b.rep.val⁻¹ ∈ listGroup (GI.Vector.Affine.Correction.corrected s.seeds.entries
    (GI.Vector.Affine.Correction.correction d.f (d.periodLift l hl)) b.generators) ↔ d.f g = d.y
  rw [GI.Vector.Affine.Correction.corrected_exact d.ρ d.f d.E.law d.quiet _ s.seeds.top _ _ hc hk,
    d.ρ.mem_cocycleKernel,d.ρ.cocycle_fiber d.f d.E.law,he]
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
