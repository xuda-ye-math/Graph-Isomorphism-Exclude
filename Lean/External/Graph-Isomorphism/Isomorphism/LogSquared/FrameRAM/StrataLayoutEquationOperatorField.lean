module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationOperatorList

@[expose] public section

/-! # The represented kernel algebra is an effective field in the active case -/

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

theorem represented (x : s.G) (hx : x ∈ s.f.ker) : d.ρ.act x ∈ d.operatorList.ring := by
  rw [← s.exact_rows,listGroup] at hx
  induction hx using Subgroup.closure_induction with
  | mem v hv => exact d.operatorList.unit_mem ((Cut.genuine d.ρ).act v) (List.mem_map_of_mem hv)
  | one => rw [d.ρ.act_one_op]; exact d.operatorList.ring.one_mem
  | mul x y _ _ u v => rw [d.ρ.act_mul_op]; exact d.operatorList.ring.mul_mem v u
  | inv x _ u => exact d.operatorList.reverse_mem (u := (Cut.genuine d.ρ).act x) u

theorem representable : d.operatorList.ring ≤ d.scalars := by
  apply d.operatorList.ring_le
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  have h : v ∈ s.f.ker := s.exact_rows.le (Subgroup.subset_closure hv)
  exact Algebra.subset_adjoin (Set.mem_range_self (f := fun k : s.f.ker => d.ρ.act k.val) ⟨v,h⟩)

theorem commute_ring (a : d.Central) (T : d.operatorList.ring) (g : s.G) :
    (d.ρ.act g : End (ZMod s.p) d.V) * T.val = T.val * (d.ρ.act g : End (ZMod s.p) d.V) :=
  (d.ρ.intertwines_iff _ _).mp (a.commute (d.representable T.property)) g (mem_top _)

theorem field (a : d.Central) (live : ¬ d.silent) : IsField d.operatorList.ring := by
  have nt : Nontrivial d.V := by
    by_contra! hn
    exact live (fun _ _ _ => Subsingleton.elim _ _)
  let _ : Nontrivial d.operatorList.V := nt
  refine d.operatorList.isField ?_ (fun T ht => a.regular T (d.representable ht))
  intro x hx y hy
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute (d.representable hy)
  rintro _ ⟨k,rfl⟩
  exact (d.commute_ring a ⟨x,hx⟩ k.val).symm
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
