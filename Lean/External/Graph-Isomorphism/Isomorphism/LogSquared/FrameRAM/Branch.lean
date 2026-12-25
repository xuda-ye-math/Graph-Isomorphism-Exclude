module

public import Isomorphism.LogSquared.FrameRAM.Solve

@[expose] public section

/-! # Restrict to a right coset and shift the complete answer back -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

structure Branch where
  a : Node
  K : Subgroup a.H
  solvable : Group.IsSolvable K
  gens : List a.H
  generates : listGroup gens = K
  u : a.H

namespace Branch
variable (b : Branch)

open GI.Position.Batches.Mixed GI.FiniteAlgebra.Dispatch

abbrev leaf : Leaf where
  a := b.a
  K := b.K
  solvable := b.solvable
  gens := internalGenerators b.K b.gens b.generates
  top := internalGenerators_top _ _ _
  target := b.a.operator b.u⁻¹ b.a.right

theorem seeds : b.leaf.gens.map b.leaf.act = b.gens.map b.a.act := by
  change (internalGenerators b.K b.gens b.generates).map (b.a.act.comp b.K.subtype) = _
  rw [internalGenerators,List.map_pmap]
  exact List.pmap_eq_map (f := b.a.act) _

theorem restricted : b.leaf.wanted = {g : b.K | g.val * b.u ∈ b.a.solutions} := by
  let ρ := b.a.v.q.task.action
  have hc := b.a.v.q.task.commutes
  unfold Leaf.wanted Node.solutions
  rw [mixedSet_eq b.leaf.lifted b.a.B.coeff (fun g => hc g.val),
    mixedSet_eq ρ b.a.B.coeff hc]
  ext g
  change ρ.subspaces.act (rowSpan b.a.F (cyclicRows b.a.B.coeff b.a.left)) g.val =
    rowSpan b.a.F (cyclicRows b.a.B.coeff (ρ.act b.u⁻¹ b.a.right)) ↔
    ρ.subspaces.act (rowSpan b.a.F (cyclicRows b.a.B.coeff b.a.left)) (g.val*b.u) =
      rowSpan b.a.F (cyclicRows b.a.B.coeff b.a.right)
  rw [← ρ.cyclic_map b.a.B.coeff hc,RightAction.act_mul,RightAction.act_eq_iff _ _ _ b.u,eq_comm]

abbrev result := Result.shift b.K.subtype b.u b.leaf.result

theorem correct : answers b.result = b.a.solutions ∩ RightSet b.K b.u := by
  erw [result,Result.shift_exact,b.leaf.correct,b.restricted,Result.shifted_hits]

end Branch

end GI.LogSquared.FrameRAM
end
