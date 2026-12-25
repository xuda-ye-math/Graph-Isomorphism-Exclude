module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationFlag

@[expose] public section

/-! # Bound the length of primary descent by the ambient prime dimension -/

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
open GI.RAM.Auxiliary.SingleExponential GI.Service
namespace Primary
open GI.Auxiliary.SingleExponential.Linearization
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Equation
variable {w : Route} {s : Source w} {d : Equation s}
attribute [local instance] finite
variable (d : Equation s)
theorem dimension : finrank (ZMod w.p) d.V = d.n := by
  rw [finrank_eq_card_basis d.b,Fintype.card_fin]

theorem top (hp : IsPGroup w.p s.f.ker) : d.level d.n = ⊤ := by
  have grow (j : ℕ) (hn : d.level j ≠ ⊤) : d.level j < d.level (j+1) := by
    obtain ⟨v,hv,he⟩ := d.motion.exists_fixed_mod (d.level j)
      (fun g => d.normal j g.val) hp (Nat.card_zmod w.p).symm.dvd hn
    exact lt_of_le_not_ge (d.nested j) (fun u =>
      hv (u ((d.next_iff j (d.normal j) v).mpr fun g hg => he ⟨g,hg⟩)))
  have limit (j : ℕ) (hn : d.level j ≠ ⊤) : j ≤ finrank (ZMod w.p) (d.level j) := by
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

theorem begin_eq (hp : IsPGroup w.p s.f.ker) : (d.layer d.n).up.fibre = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  rw [Slice.up_iff,show (d.layer d.n).U = ⊤ from d.top hp]
  exact Submodule.mem_top
end Equation
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
