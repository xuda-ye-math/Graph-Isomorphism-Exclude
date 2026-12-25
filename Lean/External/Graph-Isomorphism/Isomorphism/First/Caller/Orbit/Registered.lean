module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.First.Caller.Orbit.Reduction
public import Isomorphism.First.Caller.Raw

@[expose] public section

/-!
# Registered composition at the orbit hierarchy interface

The finite program performs the actual forward sweep, including empty
tables and repeated visits. Only the orbit restriction, the hierarchy
block, the ordinary intersection block and the candidate expansion are
supplied at this boundary.
-/

noncomputable section

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost GI.Graph.Rooted

def frameServices (r : Rates) (h : GI.CFSG.Factors) :
    Frame.Orbits.Services (Fixed.Prefix.finalRates r modelExponent) 10 :=
  fun _ hd => Fixed.Prefix.service r hd h.aut

theorem frame_reductions (r : Rates) (h : GI.CFSG.Factors) :
    Frame.Orbits.reductions (frameServices r h) = frameTables r h := rfl

def orbitProgram (k : ℕ) (restrict : RAM.Program) (levels meet : RAM.Block)
    (large : RAM.Driver.Code) : RAM.Program :=
  rawProgram k (Frame.Orbits.program 40 RAM.First.Seed.solver
    (.seq (.basic (RAM.First.relocate 0 74 restrict)) levels) meet) large

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (R : Frame.Orbits.Restriction)
    (L : Frame.Orbits.Levels 40 k (frameServices r h))
    (B : Frame.Orbits.Meet 40 k (Fixed.Prefix.finalRates r modelExponent))
    (E : Alternative.Candidate.Expansion k (registeredStrategy c r h ordinary correct priced))

theorem orbitProgram_bound :
    let K := Frame.Orbits.assemble R L B
    let I := Frame.Kernel.service (M := registeredStrategy c r h ordinary correct priced)
      K.actual le_rfl E r.operation
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (orbitProgram k (R.program 104) L.code B.code E.body)
        G H input (Budget C I.a t n d) :=
  rawProgram_bound c r h ordinary correct priced (Frame.Orbits.assemble R L B) E

include R L B E in
theorem main_of_models_and_orbits : UniformGI :=
  main_of_models_and_raw c r h ordinary correct priced (Frame.Orbits.assemble R L B) E

end GI
