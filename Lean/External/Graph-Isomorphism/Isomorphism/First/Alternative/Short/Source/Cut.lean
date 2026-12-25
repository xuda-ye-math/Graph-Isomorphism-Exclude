module

public import Isomorphism.First.Alternative.Short.Source.Channel
public import Isomorphism.First.Alternative.Short.Source.Flow

@[expose] public section

/-!
# The ordinary cut operation in its original request format

The cost allowance uses the unconverted query's own work and number
of calls, and a bound on actual returned words. It contains neither
the cost nor the data of any second pass.
-/

noncomputable section
namespace GI.Graph.FirstPlans.Alternative.Promoted

open GI.RAM GI.Faithful Candidate Candidate.Source

structure CutBlock (k : ℕ) (B : Family) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree),
    (Scales.mk d).P < x.degree+2 →
    let t := B.pick.choose hd x hs
    let q := B.cutTask hd t
    ∀ (f : B.CutAnswers t) (L : ℕ),
      (∀ z : t.frame.Request B.rules, z.val.Good (f z)) →
      (∀ z ∈ q.requests f, (z.val.wireReply (f z)).length ≤ L) →
      ∃ n, Eval (shortChannel k x.degree t.frame f) code
        (live x.degree (FrameTable.Promotion.output t))
        (live x.degree (t.promote.encodeReply (q.run f))) (q.requests f) n ∧
        n ≤ A*(x.degree+2+d+q.localCost f+(q.requests f).length+L)^b

namespace CutBlock

def volume (N : ℕ) := 16*N^20

theorem volume_pos {N : ℕ} (h : 0 < N) : 0 < volume N :=
  Nat.mul_pos (by decide) (Nat.pow_pos h)

theorem packet_bound {N : ℕ} (h : 0 < N) :
    N + N^5 ≤ volume N ∧ 16 ≤ volume N := by
  have h₀ := Nat.le_self_pow (by decide : 20 ≠ 0) N
  have h₁ := Nat.pow_le_pow_right h (by decide : 5 ≤ 20)
  unfold volume
  omega

variable {k d : ℕ} {B : Family} {x : Faithful.Input d}
    {t : Terminal x cutMonomial} {f : B.CutAnswers t}
    {p : Block} {out : Bits} {l : List (t.frame.Request B.rules)} {n N : ℕ}

theorem request_price
    (run : Eval (shortChannel k x.degree t.frame f) p
      (live x.degree (FrameTable.Promotion.output t)) (live x.degree out) l n)
    (degree : x.degree+2 ≤ N) (replies : ∀ z ∈ l, (z.val.wireReply (f z)).length ≤ N^5)
    (z : t.frame.Request B.rules) (hz : z ∈ l) :
    z.val.measure ≤ 3*volume N+n := by
  have hb := packet_bound (by omega : 0 < N)
  have he : (FrameTable.Promotion.output t).length ≤ volume N :=
    (FrameTable.Promotion.output_size t).trans
      (Nat.mul_le_mul (by decide : 15 ≤ 16) (Nat.pow_le_pow_left degree 20))
  have start : ((live x.degree (FrameTable.Promotion.output t) (witness k d)).reg 0).length ≤
      volume N := by rw [live_zero]; exact he
  have result := run.slot (witness k d) (i := 0) (by change 0 ≠ 29+k; omega) start (by
    intro i hi
    change ((live x.degree (i.val.wireReply (f i)) (witness k d)).reg 0).length ≤ _
    rw [live_zero]
    exact (replies i hi).trans (by omega))
  have hw : ((live x.degree z.val.encode (witness k d)).reg 0).length ≤
      volume N+n := result.2 z hz
  rw [live_zero] at hw
  change 16 + z.val.encode.length ≤ _
  omega

end CutBlock
end GI.Graph.FirstPlans.Alternative.Promoted
