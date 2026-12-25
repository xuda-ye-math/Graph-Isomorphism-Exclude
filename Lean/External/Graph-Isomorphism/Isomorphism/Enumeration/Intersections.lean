module

public import GIModel.Enumeration
public import Isomorphism.First.Alternative.Direct.Entry

@[expose] public section

/-!
# The compact intersection machine required by the table

A single finite program handles every degree. The reply function can
choose any valid compressed representatives. Its bit bound depends on
the degree of the actual faithful call and on the graph parameter.
-/

namespace GI.Enumeration.Table

open GI.RAM GI.Graph.FirstPlans

structure Intersections (k : ℕ) where
  program : Program
  C : ℕ
  a : ℕ
  b : ℕ
  execute : ∀ d, 5 ≤ d → ∃ g : Graph.FirstPlans.Answers d, Valid g ∧
    Block.Implements program (port (Alternative.Direct.inner k) g)
      (fun x => EnumerationBudget C a b x.degree d)

end GI.Enumeration.Table
