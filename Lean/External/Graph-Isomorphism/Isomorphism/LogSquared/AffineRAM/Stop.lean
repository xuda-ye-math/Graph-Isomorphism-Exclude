module

public import Isomorphism.LogSquared.AffineRAM.Execution

@[expose] public section

/-! # Discharge a simple frame or a quotient with no solution -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem Positive Leaf)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}
    {K : GI.LogSquared.Cyclic.Block}

open GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.First.Quartic.Inflation
namespace Split
variable (E : Simple K j)
variable (x : Positive j)

def simple (u : Source x) (hs : x.M.action.Simple)
    (he : x.M.select x.hn = .inr ⟨hs⟩) : Record E x := by
  let a := E.run ⟨x,hs⟩ u
  have b := E.priced ⟨x,hs⟩ u
  refine ⟨a.value,a.log,1,?_,by have := x.hn;omega,
    b.count.trans (Nat.le_mul_of_pos_left _ x.hn), b.events⟩
  have eq : Stack.script (a.log.map external) =
      a.log.map (GI.LogSquared.Replay.Splice.tag [false]) := by
    rw [Stack.script,List.map_map]
    rfl
  have r := execute E x (a.log.map external) a.value (.inl ⟨hs,u,he,eq,rfl⟩) (by
    intro e h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact external_ready _ _ _)
  rw [(outside a.log).1,(outside a.log).2] at r
  exact r

variable (C : x.M.Cut) (hc : x.M.select x.hn = .inl C)
    (t : Record E (x.quotient C))

def reject (ht : t.answer.answer = none) : Record E x := by
  have he : (x.x.quotient C).solutions = ∅ := by
    change (x.quotient C).x.solutions = _
    rw [← t.answer.correct,ht]
    rfl
  let a := x.x.noQuotient C he
  refine ⟨a,t.log,1+t.visits,?_,?_,?_,t.events⟩
  · have p := execute E x [t.child] a (.inr ⟨C,hc,t.answer,[],rfl,.inl ⟨ht,rfl,rfl⟩⟩)
      (fun e h => List.mem_singleton.mp h ▸ t.ready)
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Stack.weight_cons,
      show Stack.weight [] = 0 from rfl,Nat.add_zero,Record.child] using p
  · have h : t.visits + 1 ≤ 2 * C.upper.dimension := t.count
    have := C.upper_lt
    omega
  · exact t.budget.trans (Nat.mul_le_mul_right _ C.upper_lt.le)

end Split

end GI.LogSquared.ProjectionRAM.ModuleStep
end
