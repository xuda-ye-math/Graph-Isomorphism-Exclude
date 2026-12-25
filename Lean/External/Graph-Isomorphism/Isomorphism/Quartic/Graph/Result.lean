module

public import Isomorphism.Quartic.Graph.Link
public import Isomorphism.Quartic.Graph.Payload
public import Isomorphism.Quartic.Window

@[expose] public section

/-!
# Graph isomorphism from one finite paired-permutation program

Register zero carries the packet and its reply. Register forty stores
the measured degree. All higher registers are empty at the call and
restored on exit. No other bit program remains a parameter.
-/

namespace GI.Quartic

open GI.Graph.Rooted GI.Graph.Controller

/-- The same compiled program and constants work for the quartic price
and every fourth-root logarithmic window. -/
theorem payload_bound (I : PayloadImplementation (channel 40 le_rfl)) :
    let C := localCoefficient (coefficient (deg := 40) le_rfl) I.C I.b * 2 ^ (I.a * 5 ^ 4)
    let b := publicExponent (exponent (deg := 40) le_rfl) I.b
    let p := graphProgram 40 (engine le_rfl).body I.program
    0 < C ∧ (∀ n d, OnOrder p n d (QuarticBudget C I.a b n d)) ∧
      ∀ K n d : ℕ, d ^ 4 ≤ K * (1 + Nat.log 2 (n + 2)) →
        OnOrder p n d (C * (n + 2) ^ (2 * (I.a * K) + b)) := by
  intro C b p
  have run (n d : ℕ) : OnOrder p n d (QuarticBudget C I.a b n d) :=
    Rooted.linked le_rfl I.toString n d
  exact ⟨Nat.mul_pos (by unfold localCoefficient; omega) (Nat.pow_pos (by decide)),
    run, polynomial run⟩

theorem uniform_of_payload (I : PayloadImplementation (channel 40 le_rfl)) : UniformQuarticGI :=
  Rooted.uniform le_rfl I.toString

/-- Fully expanded single-packet obligation on the concrete register convention. -/
theorem uniform_of_packet (program : RAM.Program) (C a b : ℕ)
    (run : ∀ d, 5 ≤ d → ∀ w : Graph.Payload, GammaHat d (listGroup w.body.1) →
      w.FaithfulFirst → ∃ xs : w.Items, listGroup xs = w.answer ∧ xs.length ≤ w.p * w.p ∧
      ∀ s : RAM.State, (∀ i, 40 < i → s.reg i = []) → s.reg 40 = Codec.nat.put d →
        s.reg 0 = w.encode →
        ∃ cost, RAM.Executes program s (s.set 0 (w.output xs)) cost ∧
          cost ≤ C * 2 ^ (a * d ^ 4) * (w.encode.length + 2) ^ b) :
    UniformQuarticGI := by
  refine uniform_of_payload ⟨program, C, a, b, ?_⟩
  intro d hd w h hf
  obtain ⟨xs, exactAnswer, short, exec⟩ := run d hd w h hf
  exact ⟨xs, exactAnswer, short, fun s ready input => exec s ready.1 ready.2 input⟩

end GI.Quartic
