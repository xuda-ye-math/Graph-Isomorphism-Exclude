module

public import Isomorphism.Quartic.Graph.Protocol
public import GIReduce.Graph.PayloadReply
public import GIMachine.Bounded

@[expose] public section

/-!
# From paired permutations to stabilizer replies

The finite input contains two permutation tables per generator and
the colors. Exactness is checked on the paired subgroup. The faithful
first coordinate bounds the length of a returned generating list.
-/

namespace GI.Quartic

open GI.Graph GI.RAM

structure PayloadImplementation (ctx : Interface) where
  program : Program
  C : ℕ
  a : ℕ
  b : ℕ
  execute : ∀ d, 5 ≤ d → ∀ w : Payload, GammaHat d (listGroup w.body.1) → w.FaithfulFirst →
    ∃ xs : w.Items, listGroup xs = w.answer ∧ xs.length ≤ w.p * w.p ∧
      ∀ s, ctx.prepared d s → s.reg ctx.slot = w.encode →
        RunsTo program s (s.set ctx.slot (w.output xs)) (QuarticBudget C a b w.encode.length d)

namespace PayloadImplementation

variable {ctx : Interface} (I : PayloadImplementation ctx)

theorem realizes {d : ℕ} (hd : 5 ≤ d) (q : Request d) :
    ∃ r : Reply q, r.elems.length ≤ Nat.card q.P * Nat.card q.P ∧
      ∀ s, ctx.prepared d s → s.reg ctx.slot = q.payload.encode →
        RunsTo I.program s (s.set ctx.slot (replyBits q r))
          (QuarticBudget I.C I.a I.b q.payload.encode.length d) := by
  obtain ⟨xs, exactAnswer, short, run⟩ :=
    I.execute d hd q.payload q.payload_class q.first_injective
  obtain ⟨r, rfl⟩ := q.reply_exists xs exactAnswer
  rw [Request.numberedReply, List.length_map] at short
  exact ⟨r, short, run⟩

/-- Choice indexes the proof of what the single finite program returned.
The controller never calls the service at degrees below five. -/
noncomputable def solve (d : ℕ) : StringSolver d := fun q =>
  if hd : 5 ≤ d then (I.realizes hd q).choose else enumerateSolver d q

noncomputable def toString : StringImplementation ctx where
  program := I.program
  C := I.C
  a := I.a
  b := I.b
  solve := I.solve
  short := by
    intro d hd q
    rw [solve, dite_eq_left hd]
    exact (I.realizes hd q).choose_spec.1
  execute := by
    rintro d hd q s _ ⟨hs, input, rfl⟩
    rw [solve, dite_eq_left hd]
    exact (I.realizes hd q).choose_spec.2 s hs input

end PayloadImplementation

end GI.Quartic
