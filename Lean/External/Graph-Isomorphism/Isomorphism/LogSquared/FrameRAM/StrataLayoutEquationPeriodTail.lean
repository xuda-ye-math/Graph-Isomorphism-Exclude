module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationPeriodLift
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationTail
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationCentral

@[expose] public section

/-! # All original periods survive the successful quotient fibre -/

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

variable (c : GeneratorCoset s.G)

theorem tail_central (a : d.Central) : (d.tail c).Central := by
  have sub : Algebra.adjoin (ZMod s.p) (Set.range fun x : (s.tail c).f.ker =>
      d.ρ.act (x.val : Tail.group c).val) ≤ d.scalars := by
    apply Algebra.adjoin_le
    rintro _ ⟨x,rfl⟩
    exact Algebra.subset_adjoin (Set.mem_range_self (f := fun k : s.f.ker => d.ρ.act k.val)
      ⟨(x.val : Tail.group c).val,x.property⟩)
  refine ⟨?_,fun x y he => a.agreement (x : Tail.group c).val (y : Tail.group c).val he,
    fun T ht => a.regular T (sub ht)⟩
  intro T ht
  rw [LinearRight.intertwines_iff]
  exact fun g _ => (d.ρ.intertwines_iff _ _).mp (a.commute (sub ht)) (g : Tail.group c).val (mem_top _)

variable (l : List s.G) (e : listGroup l = d.periods)
theorem retained_periods (hc : answers (some c) = (d.trim l e).up.fibre) :
    d.periods ≤ Tail.group c := by
  intro g hg
  let a := (d.trim l e).up
  have r : c.rep ∈ a.fibre := by
    rw [show a.fibre = answers (some c) from hc.symm]
    change c.rep*c.rep⁻¹ ∈ listGroup c.generators
    rw [mul_inv_cancel]
    exact Subgroup.one_mem _
  have zero : a.f g = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨g,hg,rfl⟩
  have q : g*c.rep ∈ a.fibre := by
    change a.f (g*c.rep) = a.y
    rw [show a.f (g*c.rep) = a.ρ.act c.rep (a.f g) + a.f c.rep from a.E.law _ _,
      zero,map_zero,zero_add]
    exact r
  rw [show a.fibre = answers (some c) from hc.symm] at q
  exact (mul_mem_rightSet _ _ _).mp q

theorem full_offsets (hc : answers (some c) = (d.trim l e).up.fibre)
    (v : d.V) (hv : v ∈ d.offsets) : v ∈ (d.tail c).offsets := by
  obtain ⟨g,hg,rfl⟩ := hv
  let x : Tail.group c := ⟨g,d.retained_periods c l e hc hg⟩
  have hx : x ∈ (d.tail c).ρ.left.ker :=
    ((d.tail c).stationary _).mpr ((d.stationary g).mp hg.2)
  exact ⟨x,⟨hg.1,hx⟩,rfl⟩

theorem assemble (hc : answers (some c) = (d.trim l e).up.fibre)
    (r : List (s.tail c).G) (hr : listGroup r = (d.tail c).periods) :
    answers ((d.tail c).restored r hr) = s.onto c ⁻¹' d.fibre := by
  refine Eq.trans ((d.tail c).restored_exact r hr ?_ ?_) (d.tail_eq c)
  · intro g
    exact d.full_offsets c l e hc _ (tail_values c (d.trim l e) hc g)
  exact d.full_offsets c l e hc _ (tail_target c (d.trim l e) hc)
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
