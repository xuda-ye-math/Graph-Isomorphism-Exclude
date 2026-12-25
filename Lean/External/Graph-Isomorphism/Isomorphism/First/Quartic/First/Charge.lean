module

public import Isomorphism.First.Quartic.First.Call

@[expose] public section

/-!
# Charging the visible short questions

A packet in register zero can grow only through the local operations
of the source block or through an earlier reply. A bound for that
register pays for both the unary header and the two short packets.
-/

namespace GI.Quartic.Large.ShortBlock

open GI.RAM GI.Faithful
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval live)
open GI.Graph.FirstPlans.Alternative.Promoted
  (ShortCompiler witness live_zero substitution_price)

def volume (N : ℕ) := 17*N^20

variable {k d n N : ℕ} {c : Ordinary.Rules}
    {x : Faithful.Input d} {t : Terminal x cutMonomial}

theorem volume_pos (h : 0 < N) : 0 < volume N :=
  Nat.mul_pos (by decide) (Nat.pow_pos h)

theorem room (t : Terminal x cutMonomial) (degree : x.degree+2 ≤ N) :
    (shortWord t.frame).length + N + N^5 ≤ volume N ∧ 16 ≤ volume N := by
  have h : 0 < N := by omega
  have ha : N ≤ N^20 := Nat.le_self_pow (by decide) _
  have hb := Nat.pow_le_pow_right h (by decide : 5 ≤ 20)
  have hc : (shortWord t.frame).length ≤ 15*N^20 :=
    (FrameTable.Promotion.output_size t).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left degree _))
  unfold volume
  omega

theorem question_bound {f : CutAnswers c t} {p : Block} {out : Bits}
    {l : List (t.frame.Request c)}
    (run : Eval (shortChannel k x.degree t.frame f) p
      (live x.degree (shortWord t.frame)) (live x.degree out) l n)
    (degree : x.degree+2 ≤ N) (replies : ∀ z ∈ l, (z.val.wireReply (f z)).length ≤ N^5)
    (z : t.frame.Request c) (hz : z ∈ l) :
    t.promote.measure + z.val.measure ≤ 3*volume N+n := by
  obtain ⟨hs,hv⟩ := room t degree
  have start : ((live x.degree (shortWord t.frame) (witness k d)).reg 0).length ≤ volume N := by
    rw [live_zero]
    omega
  have h := run.slot (witness k d) (i := 0) (by change 0 ≠ 29+k; omega) start (by
    intro i hi
    change ((live x.degree (i.val.wireReply (f i)) (witness k d)).reg 0).length ≤ _
    rw [live_zero]
    exact (replies i hi).trans (by omega))
  have hw : ((live x.degree (ShortRead.Second.question t.promote.measure z.val)
      (witness k d)).reg 0).length ≤ volume N + n := h.2 z hz
  rw [live_zero,ShortRead.Second.question,List.length_append,Codec.nat_length] at hw
  change t.promote.measure + (16 + z.val.encode.length) ≤ _
  omega

variable {A : Solvers c} (C : ShortBlock k A) (P : ShortCompiler)

def power := C.b + max 1 C.b * max 1 P.b

def factor := C.A*((P.A+8)*(3+C.A)^(max 1 P.b)+1)

theorem price {m : ℕ} (pos : 0 < N)
    (hn : n ≤ C.A*(volume N)^C.b)
    (hm : m ≤ n*((P.A+8)*(3*volume N+n)^(max 1 P.b)+1)) :
    m ≤ C.factor P*17^(C.power P)*N^(20*C.power P) := by
  have h : m ≤ C.factor P*(volume N)^(C.power P) :=
    substitution_price (volume_pos pos) hn hm
  rw [volume,Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc] at h
  exact h

end GI.Quartic.Large.ShortBlock
