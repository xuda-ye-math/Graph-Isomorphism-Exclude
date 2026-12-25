module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyRideRead
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrice

@[expose] public section

/-! # Carry the round invariant to every restricted scalar endpoint -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.LogSquared.Positions

structure Stop where
  w : Scene
  d : ℕ
  j : Passive.Cyclic (ZMod w.route.p) w.route.B d Unit
  bases : JobBases j
  scalar : scalarFibre j.task (w.route.forth.comp j.incl).rangeRestrict

namespace Stop
variable (s : Stop)

abbrev ride : Ride := ⟨s.w.route,s.d,s.j,s.bases,s.scalar⟩
abbrev root := s.w.src
abbrev child := s.ride.child
abbrev before := s.ride.before
abbrev order : RegularOrder s.child.v.P.T s.child.Y := s.w.a.order
abbrev scene := s.w
variable {W B j r : ℕ} (h : Meter s.w.t W B j r s.root.profile)
include h

theorem afterRound : Round s.w.t W (j+1) s.child.profile :=
  ⟨s.ride.solvable,⟨s.w.inheritPanel h.panel⟩,
   s.w.price.advance s.root.v s.w.panel s.w.a.main s.w.a.completeGap h.score h.score.1⟩

theorem afterBudget : Budgeted s.w.t W B (j+1) s.child.profile := by
  refine ⟨s.afterRound h,?_,?_⟩
  · rw [roundSize,mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left _ h.size)
    have rad := Nat.pow_le_pow_left (radius_bounds h.panel.window.positive).2 2
    rw [mul_pow] at rad
    refine (Nat.add_le_add s.w.width rad).trans ?_
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  rw [roundScan,mul_assoc]
  exact (s.w.digits h.panel.window).trans (Nat.mul_le_mul_left _ h.size)

theorem afterMeter : Meter s.w.t W B (j+1) (nextRadius r) s.child.profile := by
  refine ⟨s.afterBudget h,congrArg nextRadius h.exact_radius,?_⟩
  have hp : 0 < r := h.panel.window.positive.trans_le h.exact_radius.le
  apply (radius_bounds hp).2.trans
  rw [pow_succ',mul_assoc]
  exact Nat.mul_le_mul_left _ h.fits

theorem finalSize (hj : j+1 = 8) : s.child.profile.amount ≤ finalRate*W := by
  have hp : 0 < s.w.t := h.score.1 ▸ h.panel.window.threshold
  exact s.w.price.finalSize s.root.v s.w.panel s.w.a.main s.w.a.completeGap h.score hp hj

end Stop
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
