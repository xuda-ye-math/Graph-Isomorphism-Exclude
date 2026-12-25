module

public import Isomorphism.Quartic.Graph.Fees
public import Isomorphism.Quartic.Graph.Positive
public import Isomorphism.Quartic.Graph.Protocol
public import Isomorphism.Rooted.Controller

@[expose] public section

/-!
# Linking a quartic service to the verified rooted traversal

The graph code sends at most three questions per ordered pair of
vertices. The same fixed service is used for every layer and component.
The trace already handles edgeless inputs, including order zero.
-/

namespace GI.Quartic

/-- Substitute the bit program at every call in the concrete graph controller. -/
def graphProgram (deg : ℕ) (root : RAM.Block) (sub : RAM.Program) : RAM.Program :=
  RAM.Block.link sub (RAM.GraphControl.dispatch deg
    (.seq (.basic RAM.GraphControl.components) (Graph.Greedy.compare root)))

namespace Rooted

open GI.Graph.Rooted GI.Graph.Controller

variable {deg : ℕ} (hd : 40 ≤ deg) (I : StringImplementation (channel deg hd))

/-- The local and service prices use the same degree read from the two presentations. -/
theorem measured {n : ℕ} {G H : SimpleGraph (Fin n)} {r s : Rows n}
    (hr : Presents r G) (hs : Presents s H) :
    ∃ ans, Correct G H ans ∧
      RAM.RunsIn (graphProgram deg (engine hd).body I.program)
        (encodeInput r s) ((Codec.answer n).put ans)
        (QuarticBudget (localCoefficient (coefficient hd) I.C I.b) I.a
          (publicExponent (exponent hd) I.b) n (internalDegree r s)) := by
  have five : 5 ≤ internalDegree r s := le_max_left _ _
  obtain ⟨final, work, qs, ans, eval, ok, out, count, width, localFee⟩ :=
    trace hd hr hs (I.short _ five)
  refine ⟨ans, ok, eval.runsIn out (I.execute _ five) ?_⟩
  rw [← out]
  exact GraphCost.combined qs (fun q => q.payload.encode.length) I.C I.a I.b
    localFee count (fun q hq => (width q hq).1)

/-- Direct linking needs only the factor for raising a measured degree to five. -/
theorem linked (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits)
    (hG : DegreeBound G d) (hH : DegreeBound H d) (word : GraphEncoding G H input) :
    Answers (graphProgram deg (engine hd).body I.program) G H input
      (QuarticBudget (localCoefficient (coefficient hd) I.C I.b * 2 ^ (I.a * 5 ^ 4))
        I.a (publicExponent (exponent hd) I.b) n d) := by
  obtain ⟨r, s, hr, hs, rfl⟩ := word
  obtain ⟨ans, ok, run⟩ := measured hd I hr hs
  exact answers_iff.mpr ⟨ans, ok, run.mono
    (budget_internal ((actualDegree_le_iff hr hs d).mpr ⟨hG, hH⟩))⟩

/-- A separate order-zero branch also fits the same degree and polynomial exponents. -/
theorem wrapped :
    ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers (RAM.withEmpty (graphProgram deg (engine hd).body I.program)) G H input
        (QuarticBudget (localCoefficient (coefficient hd) I.C I.b * 2 ^ (I.a * 5 ^ 4) + 9)
          I.a (publicExponent (exponent hd) I.b) n d) :=
  withEmpty_bound fun _ _ _ _ _ _ hr hs => measured hd I hr hs

include I in
theorem uniform : UniformQuarticGI := by
  refine ⟨graphProgram deg (engine hd).body I.program, _, _, _, ?_, linked hd I⟩
  exact Nat.mul_pos (by unfold localCoefficient; omega) (Nat.pow_pos (by decide))

end Rooted

end GI.Quartic
