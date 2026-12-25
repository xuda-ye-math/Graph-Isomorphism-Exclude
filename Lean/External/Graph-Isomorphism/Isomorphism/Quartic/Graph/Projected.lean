module

public import Isomorphism.Quartic.Graph.Caller
public import Isomorphism.Quartic.Graph.Result
public import Isomorphism.First.Caller.Complete

@[expose] public section

/-!
# A single table projection and a single intersection program

The retained header is sufficient to lift the short projected reply.
The code below fixes the graph controller, table preamble, return
routine and register convention independently of all price proofs.
-/

noncomputable section

namespace GI.Quartic.Table

open GI.RAM GI.Graph.FirstPlans GI.Tables GI.Bound GI.Graph.Rooted

def pairedProgram (core : Block) (sub : Program) : Program :=
  let code := Block.seq (.basic (First.preamble 0 70)) (Frame.Kernel.wrap 40 core)
  (code.link sub).rename (Frame.names 40)

def projectedProgram (core : Block) (sub : Program) : Program :=
  graphProgram 40 (engine le_rfl).body (pairedProgram core sub)

variable {k : ℕ} {r : Rates} {T : ∀ d, 5 ≤ d → Reduction r d}
    (p : Prices) (correct : ∀ d hd, (T d hd).Correct)
    (priced : ∀ d hd, Metered (T d hd) p)
    (K : Frame.Kernel 40 k T) (I : Intersections k)

def service : PayloadImplementation (channel 40 le_rfl) :=
  rooted (payload p correct priced (K.complete correct) I)

theorem service_program :
    (service p correct priced K I).program = pairedProgram K.code I.program := rfl

theorem projected_bound :
    let S := service p correct priced K I
    let C := Graph.Controller.localCoefficient (coefficient (deg := 40) le_rfl) S.C S.b *
      2 ^ (S.a * 5 ^ 4)
    let b := Graph.Controller.publicExponent (exponent (deg := 40) le_rfl) S.b
    let code := projectedProgram K.code I.program
    0 < C ∧ (∀ n d, OnOrder code n d (QuarticBudget C S.a b n d)) ∧
      ∀ K n d : ℕ, d ^ 4 ≤ K * (1 + Nat.log 2 (n + 2)) →
        OnOrder code n d (C * (n + 2) ^ (2 * (S.a * K) + b)) :=
  payload_bound (service p correct priced K I)

include p correct priced K I in
theorem uniform_of_projected : UniformQuarticGI :=
  uniform_of_payload (service p correct priced K I)

end GI.Quartic.Table
