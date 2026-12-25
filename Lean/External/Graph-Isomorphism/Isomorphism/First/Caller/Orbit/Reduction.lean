module

public import Isomorphism.First.Caller.Orbit.Program
public import GIMachine.First.Seed.Program

@[expose] public section

/-!
# Implementing the top level of the actual primitive reduction

The orbit visits are executed in the same order as the adaptive query.
Two explicit local charges surround these visits in the mathematical
plan. They do not change the ordered log or the recovered result.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Orbits

open GI.RAM GI.Tables

variable {d deg k a : ℕ} {r : Rates} (M : Services r a)

def reductions (d : ℕ) (hd : 5 ≤ d) : Reduction (PrimitiveCost.rates r a) d :=
  (M d hd).reduction ((by decide : 1 ≤ 5).trans hd)

theorem allowance (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r) :
    cost w h hf f (visits hd w h hf M) ≤
      cost w h hf f ((reductions M d hd).expand (w.firstBase h hf) (w.firstTable h hf)) := by
  let R := w.firstBase h hf
  let t := w.firstTable h hf
  have hi := charged f (t.measure R * t.measure R ^ r.operation) (visits hd w h hf M)
  exact hi.trans (charged f (t.buildUnits R * t.measure R ^ r.operation) _)

variable {M}

def raw (L : Resolver deg k M) (B : Meet deg k r) :
    Resolve.RawKernel deg k (reductions M) where
  code := program deg First.Seed.solver L.code B.code
  A := coefficient First.Seed.solver L B
  b := bound First.Seed.solver L B
  run := by
    intro d hd w h hf f hv
    let D := visits hd w h hf M
    refine ⟨(w.ambient (D.run f)).map Prod.fst,List.Perm.refl _,?_⟩
    intro s hs hw
    exact run First.Seed.solver L B hd w h hf f hv s hs hw (allowance M hd w h hf f)

def assemble (R : Restriction) (L : Levels deg k M) (B : Meet deg k r) :
    Resolve.RawKernel deg k (reductions M) :=
  raw (resolve R L) B

theorem assemble_code (R : Restriction) (L : Levels deg k M) (B : Meet deg k r) :
    (assemble R L B).code = program deg First.Seed.solver
      (.seq (.basic (First.relocate 0 (30+(deg+4)) (R.program (30+(deg+4)+30)))) L.code)
      B.code := rfl

end GI.Graph.FirstPlans.Frame.Orbits
