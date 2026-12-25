module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationFlag

@[expose] public section

/-! # Dimension and the exhaustion criterion for a primary kernel -/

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
variable {s : Session} {d : Equation s}
attribute [local instance] finite
variable (d : Equation s)
theorem dimension : finrank (ZMod s.p) d.V = d.n := by
  rw [finrank_eq_card_basis d.b,Fintype.card_fin]

theorem top (hp : IsPGroup s.p s.f.ker) : d.level d.n = ⊤ := by
  have grow (j : ℕ) (hn : d.level j ≠ ⊤) : d.level j < d.level (j+1) := by
    obtain ⟨v,hv,he⟩ := d.motion.exists_fixed_mod (d.level j)
      (fun g => d.normal j g.val) hp (Nat.card_zmod s.p).symm.dvd hn
    exact lt_of_le_not_ge (d.nested j) (fun u =>
      hv (u ((d.next_iff j (d.normal j) v).mpr fun g hg => he ⟨g,hg⟩)))
  have limit (j : ℕ) (hn : d.level j ≠ ⊤) : j ≤ finrank (ZMod s.p) (d.level j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have e : d.level j ≠ ⊤ := fun h => hn (top_unique (h.ge.trans (d.nested j)))
      exact Nat.succ_le_of_lt ((ih e).trans_lt (Submodule.finrank_lt_finrank_of_lt (grow j e)))
  by_contra hn
  have u := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
  rw [finrank_top,d.dimension] at u
  exact u.not_ge (limit _ hn)

theorem final_eq : (d.layer 0).up.fibre = d.fibre := by
  ext g
  rw [Slice.up_iff,show (d.layer 0).U = ⊥ from d.bottom,Submodule.mem_bot,sub_eq_zero]
  rfl

theorem begin_eq (hp : IsPGroup s.p s.f.ker) : (d.layer d.n).up.fibre = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  rw [Slice.up_iff,show (d.layer d.n).U = ⊤ from d.top hp]
  exact Submodule.mem_top
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
