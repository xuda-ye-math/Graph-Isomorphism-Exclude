module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.Rooted.Registered
public import Isomorphism.First.Caller.Resolve.Actual

@[expose] public section

/-!
# Registered graph isomorphism using the original table dialogue

The raw kernel receives the first packet and issues numbered wreath
requests. The program inserts the proved three-list compression before
each intersection. The traversal and all code outside the two remaining
blocks are fixed.
-/

noncomputable section

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost GI.Graph.Rooted

def rawProgram (k : ℕ) (table : RAM.Block) (large : RAM.Driver.Code) : RAM.Program :=
  kernelProgram k (table.substitute (Frame.Resolve.adapter RAM.First.Compress.routine k)) large

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (K : Frame.Resolve.RawKernel 40 k (frameTables r h))
    (E : Alternative.Candidate.Expansion k (registeredStrategy c r h ordinary correct priced))

theorem rawProgram_bound :
    let I := Frame.Kernel.service (M := registeredStrategy c r h ordinary correct priced)
      K.actual le_rfl E r.operation
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (rawProgram k K.code E.body) G H input (Budget C I.a t n d) :=
  kernelProgram_bound c r h ordinary correct priced K.actual E

include K E in
theorem main_of_models_and_raw : UniformGI :=
  main_of_models_and_kernel c r h ordinary correct priced K.actual E

end GI
