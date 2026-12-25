module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.Ordinary.Residual.AffineReplay
public import Isomorphism.First.Quartic.Ordinary.Residual.Traversal

@[expose] public section

/-!
# Running the installed layer arm

Once the reached frames satisfy the pointwise condition, the same
routine serves every reached ticket at every supported degree. The
routine is chosen before the degree, the invocation and its budget.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Components

open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Quartic.OrdinaryRAM.Regular

variable (base : Raised.Plan) (main : GI.CFSG.Factors)
    (find w : Monomial) (r : Tables.Rates) (c : ℕ → Monomial)
    (get : Sources (tariff base 0 find w r c) 0)

theorem layerProgram (clip : clipped base 0 main find w r c get) (m : ℕ) :
    ∃ l : Routine, ∀ d (hd : 5 ≤ d) (a : Invocation (install main get d hd))
      (N : ℕ), a.credit ≤ N →
      ∀ y, a.visited y → ∀ C : Controller, C.layers = l →
        (a.site y).VisibleLayers m visibleFormat C N :=
  loop base 0 find w r c main get m
    (step base 0 main find w r c get (affine_replay base main) clip)

end GI.Quartic.OrdinaryRAM.Components
