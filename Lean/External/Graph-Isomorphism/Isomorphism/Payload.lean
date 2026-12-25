module

public import GIReduce.Graph.Compress
public import Isomorphism.GraphReduction
public import GIMachine.Bounded

@[expose] public section

/-!
# Replacing the abstract string solver by a finite input problem

The implementer need only handle two permutations per generator and one
array of colors. The abstract carrier and all proofs of the class bound
are absent from the input. The internal degree is available as a separate read-only word.
-/

namespace GI.Graph

open RAM

structure PayloadImplementation (ctx : Interface) where
  program : Program
  C : Nat
  a : Nat
  b : Nat
  execute : ∀ d, 5 ≤ d → ∀ w : Payload, GammaHat d (listGroup w.body.1) → w.FaithfulFirst →
    ∃ xs : w.Items, listGroup xs = w.answer ∧ xs.length ≤ w.p * w.p ∧
      ∀ s, ctx.prepared d s → s.reg ctx.slot = w.encode →
        RunsTo program s (s.set ctx.slot (w.output xs)) (Budget C a b w.encode.length d)

variable {ctx : Interface}

namespace PayloadImplementation

variable (I : PayloadImplementation ctx)

theorem realizes {d : Nat} (hd : 5 ≤ d) (q : Request d) :
    ∃ r : Reply q, r.elems.length ≤ Nat.card q.P * Nat.card q.P ∧
      ∀ s, ctx.prepared d s → s.reg ctx.slot = q.payload.encode →
        RunsTo I.program s (s.set ctx.slot (replyBits q r))
          (Budget I.C I.a I.b q.payload.encode.length d) := by
  obtain ⟨xs, exactAnswer, short, run⟩ :=
    I.execute d hd q.payload q.payload_class q.first_injective
  obtain ⟨r, rfl⟩ := q.reply_exists xs exactAnswer
  rw [Request.numberedReply, List.length_map] at short
  exact ⟨r, short, run⟩

/-- A proof-level index for the unique decoded reply. The guard is always
satisfied at real calls. The code executed at every call is `I.program`. -/
noncomputable def solve (d : Nat) : StringSolver d := fun q =>
  if hd : 5 ≤ d then Classical.choose (I.realizes hd q) else enumerateSolver d q

noncomputable def toString : StringImplementation ctx where
  program := I.program
  C := I.C
  a := I.a
  b := I.b
  solve := I.solve
  short := by
    intro d hd q
    rw [solve, dite_eq_left hd]
    exact (Classical.choose_spec (I.realizes hd q)).1
  execute := by
    rintro d hd q s _ ⟨hs, encoded, rfl⟩
    rw [solve, dite_eq_left hd]
    exact (Classical.choose_spec (I.realizes hd q)).2 s hs encoded

end PayloadImplementation
end GI.Graph

namespace GI

open Graph

theorem main_of_payload_services {ctx : Interface} (caller : Controller ctx)
    (kernel : PayloadImplementation ctx) : UniformGI :=
  main_of_graph_services caller kernel.toString

end GI
