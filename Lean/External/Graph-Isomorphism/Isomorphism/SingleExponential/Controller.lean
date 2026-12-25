module

public import Isomorphism.SingleExponential.Budget
public import Isomorphism.Enumeration.Controller
public import Isomorphism.GraphCost
public import Isomorphism.Rooted.Controller
public import GIReduce.Graph.PayloadReply
public import GIMachine.Bounded

@[expose] public section

/-!
# From paired permutations to stabilizer replies

The finite input contains two permutation tables per generator and
the colors. Exactness is checked on the paired subgroup. The faithful
first coordinate bounds the length of a returned generating list.
-/

namespace GI.SingleExponential

open GI.Graph GI.RAM

structure PayloadImplementation (ctx : Interface) where
  program : Program
  C : ℕ
  a : ℕ
  b : ℕ
  execute : ∀ d, 5 ≤ d → ∀ w : Payload, GammaHat d (listGroup w.body.1) → w.FaithfulFirst →
    ∃ xs : w.Items, listGroup xs = w.answer ∧ xs.length ≤ w.p * w.p ∧
      ∀ s, ctx.prepared d s → s.reg ctx.slot = w.encode →
        RunsTo program s (s.set ctx.slot (w.output xs)) (SingleExponentialBudget C a b w.encode.length d)

namespace PayloadImplementation

variable {ctx : Interface} (I : PayloadImplementation ctx)

theorem realizes {d : ℕ} (hd : 5 ≤ d) (q : Request d) :
    ∃ r : Reply q, r.elems.length ≤ Nat.card q.P * Nat.card q.P ∧
      ∀ s, ctx.prepared d s → s.reg ctx.slot = q.payload.encode →
        RunsTo I.program s (s.set ctx.slot (replyBits q r))
          (SingleExponentialBudget I.C I.a I.b q.payload.encode.length d) := by
  obtain ⟨xs, exactAnswer, short, run⟩ :=
    I.execute d hd q.payload q.payload_class q.first_injective
  obtain ⟨r, rfl⟩ := q.reply_exists xs exactAnswer
  rw [Request.numberedReply, List.length_map] at short
  exact ⟨r, short, run⟩

/-- The solver indexes the replies of the finite program. It receives the
degree already computed by the controller. -/
theorem implements {d : ℕ} (hd : 5 ≤ d) :
    ∃ f : StringSolver d, Compressed f ∧ Block.Implements I.program (ctx.port f)
      (fun q => SingleExponentialBudget I.C I.a I.b q.payload.encode.length d) := by
  refine ⟨fun q => (I.realizes hd q).choose, fun q => (I.realizes hd q).choose_spec.1, ?_⟩
  rintro q s _ ⟨hs, hw, rfl⟩
  exact (I.realizes hd q).choose_spec.2 s hs hw

end PayloadImplementation
end GI.SingleExponential

namespace GI.SingleExponential.GraphCost

open GI.GraphCost

theorem fees {Q : Type*} (qs : List Q) (size : Q → ℕ) (C a b : ℕ) {n d R : ℕ}
    (count : qs.length ≤ R * n ^ 2)
    (width : ∀ q ∈ qs, size q ≤ 409600 * (n + 2) ^ 12) :
    (qs.map fun q => SingleExponentialBudget C a b (size q) d).sum ≤
      SingleExponentialBudget (R * C * 409602 ^ b) a (2 + 12 * b) n d := by
  let price := C * 2 ^ (a * d) * (409602 * (n + 2) ^ 12) ^ b
  calc
    _ ≤ qs.length * price := Query.map_sum_le _ _ _ fun q hq =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (request_padding (width q hq)) b)
    _ ≤ (R * (n + 2) ^ 2) * price :=
      Nat.mul_le_mul_right _ (count.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2)))
    _ = _ := by
      unfold price SingleExponentialBudget
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_add]
      ring

theorem combined {Q : Type*} (qs : List Q) (size : Q → ℕ) (C a b : ℕ)
    {A k n d R work : ℕ} (localWork : work ≤ A * (n + 2) ^ k)
    (count : qs.length ≤ R * n ^ 2)
    (width : ∀ q ∈ qs, size q ≤ 409600 * (n + 2) ^ 12) :
    work + (qs.map fun q => SingleExponentialBudget C a b (size q) d).sum ≤
      SingleExponentialBudget (A + R * C * 409602 ^ b) a (combinedExponent k b) n d := by
  have total := fees (d := d) qs size C a b count width
  have pos : 1 ≤ n + 2 := by omega
  have base : 1 ≤ 2 ^ (a * d) := Nat.one_le_pow _ _ (by decide)
  unfold SingleExponentialBudget combinedExponent at *
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add
    (localWork.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ base)
      (Nat.pow_le_pow_right pos (le_max_left _ _))))
    (total.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right _ _))))

end GI.SingleExponential.GraphCost

noncomputable section
namespace GI.SingleExponential

open GI.Graph.Rooted GI.Graph.Controller

/-- The controller executes exactly the same program syntax for either rate. -/
abbrev graphProgram := GI.Enumeration.graphProgram

variable (I : PayloadImplementation (channel 40 le_rfl))

/-- The trace includes the order-zero branch, local execution and both
public words. Each request in the ordered trace contributes its actual fee. -/
theorem measured {n : ℕ} {G H : SimpleGraph (Fin n)} {r s : Rows n}
    (hr : Presents r G) (hs : Presents s H) :
    ∃ ans, Correct G H ans ∧
      RAM.RunsIn (graphProgram I.program) (encodeInput r s) ((Codec.answer n).put ans)
        (SingleExponentialBudget (localCoefficient (coefficient (deg := 40) le_rfl) I.C I.b) I.a
          (publicExponent (exponent (deg := 40) le_rfl) I.b) n (internalDegree r s)) := by
  obtain ⟨f, short, exec⟩ := I.implements (show 5 ≤ internalDegree r s from le_max_left _ _)
  obtain ⟨final, work, qs, ans, eval, ok, out, count, width, localFee⟩ :=
    trace (deg := 40) le_rfl hr hs short
  refine ⟨ans, ok, eval.runsIn out exec ?_⟩
  rw [← out]
  exact GraphCost.combined qs (fun q => q.payload.encode.length) I.C I.a I.b
    localFee count (fun q hq => (width q hq).1)

theorem linked (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits)
    (hG : DegreeBound G d) (hH : DegreeBound H d) (word : GraphEncoding G H input) :
    Answers (graphProgram I.program) G H input
      (SingleExponentialBudget (localCoefficient (coefficient (deg := 40) le_rfl) I.C I.b *
        2 ^ (I.a * 5)) I.a (publicExponent (exponent (deg := 40) le_rfl) I.b) n d) := by
  obtain ⟨r, s, hr, hs, rfl⟩ := word
  obtain ⟨ans, ok, run⟩ := measured I hr hs
  exact answers_iff.mpr ⟨ans, ok, run.mono
    (budget_internal ((actualDegree_le_iff hr hs d).mpr ⟨hG, hH⟩))⟩

include I in
theorem uniform_of_payload : UniformSingleExponentialGI := by
  refine ⟨graphProgram I.program, _, _, _, ?_, linked I⟩
  exact Nat.mul_pos (by unfold localCoefficient; omega) (Nat.pow_pos (by decide))

end GI.SingleExponential
