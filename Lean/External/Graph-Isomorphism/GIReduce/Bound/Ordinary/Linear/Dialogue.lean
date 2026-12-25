module

public import GIReduce.Bound.Ordinary.Linear.Price

@[expose] public section

/-!
# A single request followed by descent through the kernel

Each return step checks membership before using the previous reply.
Raw answers have the same charge bounds as answers satisfying the
intersection and compression specifications.
-/

namespace GI.Faithful.Ordinary

open GI.Bound GI.Faithful.Layer

def reading (e : ℕ) := (Monomial.mk 0 (8+e)).substitute packetPrice

def returnPrice (e : ℕ) := (Internal.linearPrice e).plus (reading e)

namespace Frame

variable {d : ℕ} {j : Internal d} (F : Frame j) (hd : 5 ≤ d) (e : ℕ)

def actualFee (visits : ℕ) :=
  let t := j.single hd
  j.linearUnits hd * t.measure^e + t.stairFee (F.route hd) e visits

theorem actualFee_bound {visits : ℕ}
    (h : visits ≤ (F.route hd).levels * 2^(6*(j.single hd).q)) :
    F.actualFee hd e visits ≤ (Internal.linearPrice e).eval (Scales.mk d).F j.measure := by
  let t := j.single hd
  rw [Internal.linearPrice,Monomial.substitute_eval,
    show (Monomial.mk 0 13).eval (Scales.mk d).F j.measure = j.measure^13 by simp [Monomial.eval]]
  apply le_trans _ (Monomial.mono_size _ _ (j.single_size hd))
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans t.min_measure))
  apply Nat.add_le_add _ (t.stair_price (F.route hd) e h)
  rw [Monomial.eval,pow_zero,one_mul,pow_add]
  exact Nat.mul_le_mul_right _ (j.linearUnits_bound hd)

def responseCost := (F.question hd).pureTop.measure^(8+e)

theorem response_bound :
    F.responseCost hd e ≤ (reading e).eval (Scales.mk d).F j.measure := by
  rw [reading,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  apply Nat.pow_le_pow_left
  rw [packetPrice,Monomial.eval,pow_zero,one_mul]
  exact F.question_length hd

def process (z : (F.question hd).pureTop.Reply) : j.Reply × ℕ :=
  let t := j.single hd
  let out := t.fromTop (F.route hd) ((F.question hd).read z)
  (j.recoverSingle hd (t.finishPairs out),F.actualFee hd e out.visits + F.responseCost hd e)

theorem process_good (z : (F.question hd).pureTop.Reply) (hz : (F.question hd).pureTop.Good z) :
    j.Good (F.process hd e z).1 := by
  apply j.recoverSingle_good hd
  exact ((j.single hd).fromTop_good (F.route hd) ((F.question hd).read_good z hz).1).1

theorem process_price (z : (F.question hd).pureTop.Reply) :
    (F.process hd e z).2 ≤ (returnPrice e).eval (Scales.mk d).F j.measure :=
  (Nat.add_le_add (F.actualFee_bound hd e ((j.single hd).fromTop_visits _ _))
    (F.response_bound hd e)).trans (Monomial.plus_eval _ _ (Scales.mk d).F_pos
      ((by decide : 2 ≤ 16).trans j.min_measure))

variable {c : Rules} (a : F.Allowed c (F.question hd).pureTop)

def send : Query (fun z : F.Request c => z.val.Reply) j.Reply :=
  .ask ⟨(F.question hd).pureTop,a⟩ fun z =>
    let p := F.process hd e z
    .charge p.2 (.done p.1)

variable (f : ∀ z : F.Request c, z.val.Reply)

theorem send_good (hf : ∀ z ∈ (F.send hd e a).requests f, z.val.Good (f z)) :
    j.Good ((F.send hd e a).run f) := by
  exact F.process_good hd e _ (hf ⟨_,a⟩ (List.mem_cons_self ..))

theorem send_price :
    (F.send hd e a).localCost f ≤ (returnPrice e).eval (Scales.mk d).F j.measure := by
  simp only [send,Query.localCost,Nat.add_zero]
  exact F.process_price hd e _

end Frame
end GI.Faithful.Ordinary
