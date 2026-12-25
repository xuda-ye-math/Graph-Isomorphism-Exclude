module

public import Isomorphism.LogSquared.GraphRAM.Payload
public import Isomorphism.Recovery.Full

@[expose] public section

/-! # One graph program with charged cleanup and the two complete groups -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.GraphRAM
open GI.Graph.Rooted GI.Graph.Controller GI.RAM GI.RAM.Recovery

variable (I : PayloadImplementation (channel 40 le_rfl))

/-- The weaker price is used only to invoke the controller's state-restoration
lemma for the very same program. Its running-time argument is independent. -/
def forCleanup : SingleExponential.PayloadImplementation (channel 40 le_rfl) where
  program := I.program
  C := 1
  a := 64 * I.a
  b := I.b
  execute := by
    intro d hd w h hf
    obtain ⟨xs,hg,hl,run⟩ := I.execute d hd w h hf
    refine ⟨xs,hg,hl,?_⟩
    intro s hs hw
    apply (run s hs hw).mono
    rw [LogSquaredBudget.scale,SingleExponentialBudget,one_mul]
    apply Nat.mul_le_mul_right
    apply le_trans (Nat.pow_le_pow_left ((Scales.mk d).P_le_W_pow (show 2 ≤ d by omega)) I.a)
    change (((2:ℕ)^d) ^ 64) ^ I.a ≤ _
    rw [← pow_mul,← pow_mul,Nat.mul_comm d]

abbrev factor := localCoefficient (coefficient (deg := 40) le_rfl) 1 I.b
abbrev exponentBound := publicExponent (Graph.Rooted.exponent (deg := 40) le_rfl) I.b

theorem measured {n : ℕ} {G H : SimpleGraph (Fin n)} {r s : Rows n}
    (hr : Presents r G) (hs : Presents s H) :
    ∃ ans, Correct G H ans ∧
      RunsIn (SingleExponential.graphProgram I.program) (encodeInput r s) ((Codec.answer n).put ans)
        (SingleExponentialBudget (factor I) I.a (exponentBound I) n
          (Nat.clog 2 (internalDegree r s + 2)^2)) := by
  obtain ⟨f, short, exec⟩ := I.implements (show 5 ≤ internalDegree r s from le_max_left _ _)
  obtain ⟨final, work, qs, ans, eval, ok, out, count, width, localFee⟩ :=
    trace (deg := 40) le_rfl hr hs short
  refine ⟨ans, ok, eval.runsIn out exec ?_⟩
  rw [← out]
  have h := SingleExponential.GraphCost.combined qs (fun q => q.payload.encode.length)
    1 I.a I.b (d := Nat.clog 2 (internalDegree r s + 2)^2) localFee count
    (fun q hq => (width q hq).1)
  simp only [SingleExponentialBudget,LogSquaredBudget,one_mul] at h ⊢
  exact h

theorem normalize {n d δ C a b : ℕ} (h : δ ≤ d) :
    SingleExponentialBudget C a b n (Nat.clog 2 (max 5 δ + 2)^2) ≤
      LogSquaredBudget a (b + Nat.clog 2 (C * 2 ^ (a * 9))) n d := by
  apply le_trans _ (SingleExponential.budget_normalized (C * 2 ^ (a * 9)) a b n
    (Nat.clog 2 (d + 2)^2))
  unfold SingleExponentialBudget
  rw [Nat.mul_assoc C (2 ^ (a * 9)), ← Nat.pow_add, ← Nat.mul_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (LogSquaredBudget.internal h))))

include I in
theorem service :
    ∃ (p : Program) (a b : ℕ), Recovery.Service p (LogSquaredBudget a b) := by
  let p := SingleExponential.graphProgram I.program
  let b := exponentBound I + Nat.clog 2 (factor I * 2 ^ (I.a * 9))
  refine ⟨reusable p (width p) 0,I.a,b+Nat.clog 2 (4*width p+3),?_⟩
  intro n d G H r s hr hs hg hh
  obtain ⟨ans,ok,run⟩ := measured I hr hs
  have bd : RunsIn p (encodeInput r s) ((Codec.answer n).put ans) (LogSquaredBudget I.a b n d) :=
    run.mono (normalize ((actualDegree_le_iff hr hs d).mpr ⟨hg,hh⟩))
  have done := SingleExponential.call_reusable (forCleanup I) hr hs bd 0 (State.initial [])
  rw [Recovery.zero_gap,Recovery.zero_gap] at done
  exact ⟨ans,ok,done.mono (Recovery.sweep_bound (width p) I.a b n (Nat.clog 2 (d+2)^2))⟩

open GI.LogSquared.Wide.Wire GI.Graph.FirstPlans

theorem joint {f : Responses} (main : GI.CFSG.Factors) (P : FaithfulPort f 41)
    (hf : ∀ d hd, Valid (f d hd)) :
    ∃ p a b, FullBound p a b ∧ LogSquared.Measured p a b := by
  obtain ⟨_,_,_,h⟩ := service (install main P hf)
  exact h.joint

end GI.LogSquared.GraphRAM
