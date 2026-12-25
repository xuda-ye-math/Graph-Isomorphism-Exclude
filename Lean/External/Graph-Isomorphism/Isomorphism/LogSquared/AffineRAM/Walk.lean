module

public import Isomorphism.LogSquared.AffineRAM.Join

@[expose] public section

/-! # The two subdimensions add to the initial dimension -/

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


def descend (x : Positive j) (u : Source x) : Record E x := by
  cases hc : x.M.select x.hn with
  | inr hs => exact simple E x u hs.down hc
  | inl C =>
    let t := descend (x.quotient C) (upper x u C)
    cases he : t.answer.answer with
    | none => exact reject E x C hc t he
    | some g =>
      have hg : g.solutions = (x.x.quotient C).solutions := by
        change g.solutions = (x.quotient C).x.solutions
        rw [← t.answer.correct,he]
        rfl
      let hl := t.answer.short g he
      let r := descend (x.residual C g hg hl) (lower x u C g hg hl)
      exact accept E x C hc t g he hg r
termination_by x.M.dimension
decreasing_by
  all_goals
    first | exact C.upper_lt | exact C.lower_lt

end Split

end GI.LogSquared.ProjectionRAM.ModuleStep
end
