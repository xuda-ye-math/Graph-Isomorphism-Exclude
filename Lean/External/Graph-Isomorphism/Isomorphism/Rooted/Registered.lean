module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.Rooted.Controller
public import Isomorphism.First.Caller.Registered

@[expose] public section

/-!
# The registered theorem after discharging graph traversal

Register 40 is a fixed address, independent of the graph degree. The
caller uses addresses through 36 for the trial, restores all temporary
registers above 40 before each call, and records the measured degree in
register 40. The table caller's register permutation is valid at this
address by the inclusive bound on its layout.
-/

noncomputable section

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost GI.Graph.Rooted

def kernelProgram (k : ℕ) (table : RAM.Block) (large : RAM.Driver.Code) : RAM.Program :=
  packetProgram 40 k (engine (deg := 40) le_rfl).body table large

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (K : Frame.Kernel 40 k (frameTables r h))
    (E : Alternative.Candidate.Expansion k (registeredStrategy c r h ordinary correct priced))

theorem kernelProgram_bound :
    let I := Frame.Kernel.service (M := registeredStrategy c r h ordinary correct priced)
      K le_rfl E r.operation
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (kernelProgram k K.code E.body) G H input (Budget C I.a t n d) :=
  packetProgram_bound c r h ordinary correct priced le_rfl (body_solves le_rfl) K E

include K E in
theorem main_of_models_and_kernel : UniformGI :=
  main_of_models_and_packets c r h ordinary correct priced le_rfl (body_solves le_rfl) K E

end GI
