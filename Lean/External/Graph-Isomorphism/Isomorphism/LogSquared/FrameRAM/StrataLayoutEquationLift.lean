module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationTranslations

@[expose] public section

/-! # Solve absolute displacements in the kernel and restore the entire fibre -/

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
variable (d : Equation s)

abbrev subgroup (_d : Equation s) := Pullback.numbered (s.old.comp s.f.ker.subtype)
  (s.faithful.comp s.f.ker.subtype_injective)
abbrev generators (_d : Equation s) := asMembers s.f.ker s.rows s.exact_rows
abbrev lift : d.V → Option (GeneratorCoset s.f.ker) := additiveFiber (BasisRAM.axes d.b) d.subgroup.D.ρ d.subgroup.D.points
  d.generators (fun x => d.f x.val)

theorem lift_exact (h : d.silent) (v : d.V) :
    answers (d.lift v) = {g : s.f.ker | d.f g.val = v} := by
  refine additiveFiber_exact _ d.subgroup.D.ρ d.subgroup.D.points d.generators
    (fun x : s.f.ker => d.f x.val) v d.subgroup.D.faithful d.subgroup.D.covers
    (asMembers_generated _ _ _) ?_
  intro g t
  exact translated d.ρ d.f d.E.law _ h g.val t.property

theorem success (h : d.silent) (v : d.V) (hv : v ∈ d.U h) :
    ∃ b, d.lift v = some b ∧ d.f b.rep.val = v ∧
      ∀ n : s.f.ker, n ∈ listGroup b.generators ↔ d.f n.val = 0 := by
  have z := d.lift_exact h v
  cases hb : d.lift v with
  | none =>
    obtain ⟨n,hn,he⟩ := hv
    have t : (⟨n,hn⟩ : s.f.ker) ∈ answers (d.lift v) := z.symm ▸ he
    rw [hb] at t
    exact False.elim t
  | some b =>
    rw [hb] at z
    have e : d.f b.rep.val = v := by
      change b.rep ∈ {g : s.f.ker | d.f g.val = v}
      rw [← z]
      change b.rep * b.rep⁻¹ ∈ listGroup b.generators
      rw [mul_inv_cancel]
      exact Subgroup.one_mem _
    refine ⟨b,rfl,e,fun n => ?_⟩
    have k := Set.ext_iff.mp z (n*b.rep)
    change n * b.rep * b.rep⁻¹ ∈ listGroup b.generators ↔ d.f (n.val*b.rep.val) = v at k
    rwa [mul_inv_cancel_right,translated d.ρ d.f d.E.law _ h _ b.rep.property,e,add_eq_right] at k

abbrev corrected := GI.Vector.Affine.Correction.full d.f s.seeds.entries d.lift d.y

theorem corrected_exact (h : d.silent) (all : ∀ g, d.f g ∈ d.U h)
    (target : d.y ∈ d.U h) : answers d.corrected = d.fibre := by
  have hc (g : s.G) : d.f (GI.Vector.Affine.Correction.correction d.f d.lift g).val = -d.f g := by
    obtain ⟨b,hb,he,_⟩ := d.success h _ ((d.U h).neg_mem (all g))
    rw [GI.Vector.Affine.Correction.correction,hb]
    exact he
  obtain ⟨b,hb,he,hk⟩ := d.success h d.y target
  rw [corrected,GI.Vector.Affine.Correction.full,hb,Option.map_some]
  ext g
  change g * b.rep.val⁻¹ ∈ listGroup (GI.Vector.Affine.Correction.corrected s.seeds.entries
    (GI.Vector.Affine.Correction.correction d.f d.lift) b.generators) ↔ d.f g = d.y
  rw [GI.Vector.Affine.Correction.corrected_exact d.ρ d.f d.E.law h _ s.seeds.top _ _ hc hk,
    d.ρ.mem_cocycleKernel,d.ρ.cocycle_fiber d.f d.E.law,he]
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
