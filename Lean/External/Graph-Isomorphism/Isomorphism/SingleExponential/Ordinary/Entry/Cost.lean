module

public import Isomorphism.First.Quartic.Ordinary.Residual.PaidTurn
public import GIReduce.Bound.SingleExponential.Ordinary.Dialogue

@[expose] public section

/-!
# Paying the mixed transcript with the single frame reserve

The wire is run with a common input bound. The proof permits the
request parameter inside a fixed power of the reserve. Only the degree,
the ordinary packet and the transcript are supplied to the program.
-/

noncomputable section

namespace GI.SingleExponential.Frames

open GI.RAM GI.RAM.FrameTable.Promotion GI.Faithful GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame GI.Quartic.OrdinaryRAM

set_option exponentiation.threshold 1024

universe u v

private theorem enlarged (d r n : ℕ) :
    2+d+r^64+n ≤ (2+d+r+n)^65 := by
  let N := 2+d+r+n
  have h₁ : 2+d+n ≤ N := by unfold N; omega
  have h₂ : r^64 ≤ N^64 := Nat.pow_le_pow_left (by unfold N; omega) _
  have h₃ : N ≤ N^64 := Nat.le_self_pow (by decide) _
  have h₄ := Nat.mul_le_mul_left (N^64) (show 2 ≤ N by unfold N; omega)
  change _ ≤ N^65
  rw [show (65 : ℕ) = 64+1 by decide, pow_succ N 64]
  omega

variable {m d : ℕ} {j : Internal d} {R : Frame j} {c : Rules}

theorem replay_mixed (K : Kernels) (P : Prepare m)
    (T : Execution.{u,v} R c) (f : GI.Quartic.Large.Linear.Answers R c.aggregate)
    (W : Wire T.B (fun z : R.Request c => z.val.Reply))
    (hw : W.input T.root = initialVisible R)
    (hy : ∀ a, W.output T.root a = j.encodeReply (cast T.result a))
    (hlog : W.pair (inner f) = pair (inner f))
    (hd : 5 ≤ d) (he : R.Exact) (entry : GI.Quartic.Large.Entry R) (compact : j.Compact)
    (hc : T.program.count (inner f) T.root ≤ j.measure ^ GI.Bound.HeightScale.visitExponent)
    (fee : ℕ) (hf : fee ≤ 2+d+j.measure+(packet R).length+(reserve j)^64)
    (run : W.Executes T.program (inner f) T.root m d K.code (K.factor * fee^K.power))
    {v out : Bits} (seen : GI.Quartic.Large.Linear.Visit f v out (GI.Quartic.Large.Replay.start R)
      T.expand)
    (s : State) (hs : Ports (6+m) s) (hd' : s.reg 26 = Codec.nat.put d) :
    RunsTo (P.paidCode K) (s.set 0 v) (s.set 0 out)
      (P.coefficient K * (2+d+reserve j+v.length)^(65*P.exponent K)) := by
  rw [Wire.Executes,Wire.result,hw,hy,hlog] at run
  have done := P.replay K hd R he entry compact ((reserve j)^64) run
    (Nat.mul_le_mul hc (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf _)))
    (observe T f seen) s hs hd'
  rw [Nat.pow_mul]
  exact done.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (enlarged _ _ _) _))

end GI.SingleExponential.Frames
