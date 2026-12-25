module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.Controller.Assembly
public import Isomorphism.First.Caller.Complete

@[expose] public section

/-!
# Registered graph isomorphism from three local code components

The program syntax uses the rooted comparison block, the table packet
kernel and the large candidate dialogue. The classification statement
and the ordinary models supply proofs and rates only.
-/

noncomputable section

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost

def packetProgram (deg k : ℕ) (root table : RAM.Block) (large : RAM.Driver.Code) :
    RAM.Program :=
  Frame.program deg k
    (RAM.GraphControl.dispatch deg (.seq (.basic RAM.GraphControl.components)
      (Graph.Greedy.compare root)))
    (Frame.Kernel.wrap deg table) large

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {deg k A b : ℕ} (hd : 40 ≤ deg) {body : RAM.Block}
    (root : Graph.Rooted.Solves (Graph.Rooted.channel deg hd) body A b)
    (K : Frame.Kernel deg k (frameTables r h))
    (E : Alternative.Candidate.Expansion k (registeredStrategy c r h ordinary correct priced))

include root in
theorem packetProgram_bound :
    let I := Frame.Kernel.service (M := registeredStrategy c r h ordinary correct priced)
      K hd E r.operation
    let C := combinedC (4865+A) I.C I.b * 2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (b+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (packetProgram deg k body K.code E.body) G H input (Budget C I.a t n d) := by
  have hdeg : 31 ≤ (Graph.Rooted.channel deg hd).degree := by change 31 ≤ deg; omega
  obtain ⟨ha,hb⟩ := Graph.Controller.ofRooted_prices hdeg root
  rw [← ha,← hb]
  exact Frame.Kernel.public_program (M := registeredStrategy c r h ordinary correct priced)
    K hd E r.operation (Graph.Controller.ofRooted hdeg root)

include root K E in
theorem main_of_models_and_packets : UniformGI :=
  Frame.Kernel.uniform (M := registeredStrategy c r h ordinary correct priced)
    K hd E r.operation
    (Graph.Controller.ofRooted (by change 31 ≤ deg; omega) root)

end GI
