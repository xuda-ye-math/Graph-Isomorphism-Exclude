module

public import GIReduce.Bound.Ordinary.Perfect.Valid

@[expose] public section

/-!
# One query for an arbitrary perfect chief section

A nonempty incoming coset triggers a diagonal comparison on the
conjugation action. The two permutations need only agree in that
image since the upper quotient was handled earlier.
-/

namespace GI.Faithful.Ordinary.Perfect

open GI.Bound GI.Faithful.Layer GI.Simple GI.Faithful.Inflated

variable {d a : ℕ} {j : Internal d} {c q : Rules} {F : Frame j} {hd : 5 ≤ d}
    {L V : Slice (j.single hd).J} {v : PerfectStep L V}

structure Support (c q : Rules) (a : ℕ) (j : Internal d) : Prop where
  bits : (Perfect.bits a).eval (Scales.mk d).P j.measure ≤
    q.prices.bits.eval (Scales.mk d).P j.measure
  degree : (base a c).eval (Scales.mk d).P (Nat.clog 2 j.measure+1) ≤
    q.base.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)

variable (H : Support c q a j) (bound : ExceptionalOrder.{0} d a) (e : ℕ)
    (h : Narrow F hd c v) (z : (j.single hd).Pairs)
    (x : GeneratorCoset ((j.single hd).Source × (j.single hd).Source))

def question (H : Support c q a j) (h : Narrow F hd c v) :
    Plain.Question F q :=
  ⟨testOne hd v bound x,(packet_bits hd v bound x).trans H.bits,
    (local_degree F hd c v bound x h).trans (Nat.mul_le_mul_left _ H.degree)⟩

def localFee (v : PerfectStep L V) :=
  let r := v.recover hd bound
  preparation v a + r.2 +
    ((j.single hd).measure + x.generators.length + (testOne hd v bound x).measure)^(16+e)

def play (H : Support c q a j) (h : Narrow F hd c v) :
    Query (fun u : F.Request q => u.val.Reply) (j.single hd).Pairs :=
  match z.answer with
  | none => .done z
  | some x =>
    .charge (localFee bound e x v) <|
      (Plain.ask hd e (question bound x H h)).bind fun r =>
        .done (returned _ (v.recover hd bound).1 z x r)

variable (f : ∀ u : F.Request q, u.val.Reply)

theorem valid (hz : (j.single hd).Valid V z)
    (hf : ∀ u ∈ (play bound e z H h).requests f, u.val.Good (f u)) :
    (j.single hd).Valid L ((play bound e z H h).run f) := by
  unfold play at hf ⊢
  split
  · rename_i he
    exact empty_valid _ _ v.chief.strict.le hz he
  · rename_i y he
    rw [he] at hf
    simp only [Query.requests,Query.requests_bind,List.append_nil] at hf
    simp only [Query.run,Query.run_bind]
    exact returned_valid _ _ z y hz he _ (Plain.correct hd e (question bound y H h) f hf)

theorem short :
    (j.single hd).ShortList ((play bound e z H h).run f) := by
  unfold play
  split
  · rename_i he
    intro y hy
    exact False.elim (Option.some_ne_none _ (hy.symm.trans he))
  · simp only [Query.run,Query.run_bind]
    exact returned_short _ _ _ _ _

theorem visits : ((play bound e z H h).run f).visits = z.visits := by
  unfold play
  split
  · rfl
  · simp only [Query.run,Query.run_bind,returned]

theorem calls : ((play bound e z H h).requests f).length ≤ 1 := by
  unfold play
  split
  · exact Nat.zero_le _
  · rename_i y _
    simp only [Query.requests,Query.requests_bind,List.append_nil]
    exact (Plain.priced hd e (question bound y H h) f).2.le

end GI.Faithful.Ordinary.Perfect
