module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.First.Exact
public import Isomorphism.First.Link

@[expose] public section

/-!
# An exact-frame strategy with two independently implementable routines

The table routine depends only on the fixed rates and the simple group
estimate. The ordinary structural algorithm appears in the compact
intersection routine alone. Literal simulation of its charged result
requires no separate assumption of semantic correctness.
-/

namespace GI.Graph.FirstPlans

open GI.Faithful GI.RAM

def Intersections.direct {inner : Interface} (M : Strategy)
    (program : Program) (C b : ℕ)
    (run : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d),
      let y := (M.services d hd).solve x
      ∀ s, inner.prepared d s → s.reg inner.slot = x.payload.encode →
        RunsTo program s (s.set inner.slot (x.encodeReply y.answer))
          (C * (x.degree + 2 + d + y.tree.cost)^b)) :
    Intersections inner M.first.services where
  program := program
  C := C
  b := b
  execute := by
    intro d hd
    refine ⟨fun x => ((M.services d hd).solve x).answer,
      (M.services d hd).correct (M.serviceCorrect d hd), ?_⟩
    rintro x s _ ⟨hs, hw, rfl⟩
    exact run d hd x s hs hw

end GI.Graph.FirstPlans

noncomputable section

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans

def frameTables (r : Rates) (h : GI.CFSG.Factors)
    (d : ℕ) (hd : 5 ≤ d) :
    Reduction (Ordinary.Matching.rates r modelExponent) d :=
  Ordinary.Matching.tables r hd h.aut

variable (c : Ordinary.Rules) (r : Rates)
    (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Structural c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)

theorem firstFramePlans_tables :
    (firstFramePlans c r h ordinary correct priced).tables = frameTables r h := rfl

theorem main_of_models_and_linkedTable {ctx inner : Graph.Interface}
    (controller : Graph.Controller ctx)
    (caller : Caller ctx inner (frameTables r h))
    (sub : Intersections inner (firstFramePlans c r h ordinary correct priced).services) :
    UniformGI :=
  main_of_models_and_firstTable c r h ordinary correct priced controller
    (link (firstFramePlans c r h ordinary correct priced) caller sub)

end GI
