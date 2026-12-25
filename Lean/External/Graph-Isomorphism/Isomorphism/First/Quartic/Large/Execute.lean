module

public import GIReduce.Bound.Quartic.Driver.Accounting
public import Isomorphism.First.Driver.Program
public import Isomorphism.Quartic.Graph.Simulation

@[expose] public section

/-!
# A stack implementation on the table caller's intersection port

The local program restores the caller's complete state except for the
reply register. Its polynomial overhead is charged once to the total
work of the tree. The branch and price hypotheses can both be obtained
from a single local step estimate.
-/

namespace GI.Quartic.Large

open GI.RAM GI.Graph.FirstPlans

variable {ctx : Graph.Interface} {D : Drivers} (K : Stack ctx D)
    (correct : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d), x.Good ((D d hd).solve x).answer)

include correct

theorem execute_of_cost {r a b : ℕ}
    (branches : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d),
      ((D d hd).solve x).tree.Branches (Scales.mk d).P 0 r)
    (price : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d),
      ((D d hd).solve x).tree.cost ≤ QuarticBudget 1 a b x.degree d)
    (d : ℕ) (hd : 5 ≤ d) :
    let t := K.k + 1 + 8*r
    ∃ g : Graph.FirstPlans.Answers d, Valid g ∧ Block.Implements K.program (port ctx g)
      (fun x => QuarticBudget ((K.A + 11) * 3^t) ((a + 1) * t) ((b + 1) * t) x.degree d) := by
  intro t
  refine ⟨fun x => ((D d hd).solve x).answer,correct d hd,?_⟩
  rintro x s _ ⟨hs,hw,rfl⟩
  have run := K.execute correct branches d hd x s hs hw
  rw [Nat.zero_add] at run
  exact run.mono (QuarticBudget.overhead (K.A + 11) t (price d hd x))

/-- The two branch exponents and the local price fix all constants
before the degree and the particular request are supplied. -/
theorem execute {a b e l : ℕ}
    (priced : ∀ d (hd : 5 ≤ d), StepPrice (D d hd) a b e l) (d : ℕ) (hd : 5 ≤ d) :
    let t := K.k + 1 + 8*(a+b)
    let u := l + 1 + 4*(2*(a+b))
    ∃ g : Graph.FirstPlans.Answers d, Valid g ∧ Block.Implements K.program (port ctx g)
      (fun x => QuarticBudget ((K.A + 11) * 3^t) ((e + 1) * t) ((u + 1) * t) x.degree d) :=
  execute_of_cost K correct (fun d hd => (priced d hd).stack hd)
    (fun d hd => (priced d hd).cost) d hd

end GI.Quartic.Large
