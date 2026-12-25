module

public import Isomorphism.LogSquared.AffineRAM.Stop

@[expose] public section

/-! # Restore a solution after the two smaller affine calls -/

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

variable (C : x.M.Cut) (hc : x.M.select x.hn = .inl C)
    (t : Record E (x.quotient C))

def accept (g : GeneratorCoset x.M.G) (he : t.answer.answer = some g)
    (hg : g.solutions = (x.x.quotient C).solutions)
    (r : Record E (x.residual C g hg (t.answer.short g he))) : Record E x := by
  let a := x.x.restore C g hg r.answer
  refine ⟨a,t.log ++ r.log,1+(t.visits+r.visits),?_,?_,?_,?_⟩
  · have p := execute E x [t.child,r.child] a
      (.inr ⟨C,hc,t.answer,[Stack.tagged r.child],rfl,
        .inr ⟨g,he,hg,r.answer,rfl,rfl⟩⟩) (by
          intro e h
          rcases List.mem_cons.mp h with h|h
          · exact h ▸ t.ready
          · exact List.mem_singleton.mp h ▸ r.ready)
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Stack.weight_cons,
      show Stack.weight [] = 0 from rfl,Nat.add_zero,Record.child] using p
  · have hu : t.visits + 1 ≤ 2 * C.upper.dimension := t.count
    have hl : r.visits + 1 ≤ 2 * C.lower.dimension := r.count
    have := C.sum_eq
    omega
  · rw [List.length_append,← C.sum_eq,Nat.add_mul,Nat.add_comm]
    exact Nat.add_le_add r.budget t.budget
  · intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact t.events _ h
    · exact r.events _ h

end Split

end GI.LogSquared.ProjectionRAM.ModuleStep
end
