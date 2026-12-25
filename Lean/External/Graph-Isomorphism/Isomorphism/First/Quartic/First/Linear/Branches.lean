module

public import Isomorphism.First.Quartic.First.Linear.Trace

@[expose] public section

/-!
# Recovering an empty reply and accounting for the linear prefix

An empty answer remains empty through every kernel layer. The work
available to the first probe includes the initial chain and, on failure,
the construction of the prescribed quotient. The latter is charged on
both the single request path and the hard path.
-/

noncomputable section

namespace GI.Quartic.Large.Linear

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Layer Replay

variable {d : ℕ} {j : Internal d} {F : Frame j} {c : Rules}

theorem carry_empty (t : TopQuestion d) {cap : ℕ} {T B : Slice t.J}
    (p : Stairs cap T B) : t.carry p ⟨none,0⟩ = ⟨none,0⟩ := by
  induction p with
  | done | stop => rfl
  | step _ _ _ _ ih => rw [TopQuestion.carry,ih]; rfl

theorem process_empty (F : Frame j) (hd : 5 ≤ d) (e : ℕ) :
    (F.process hd e none).1 = none := by
  change j.recoverSingle hd ((j.single hd).finishPairs
    ((j.single hd).carry (F.route hd) ⟨none,0⟩)) = none
  rw [carry_empty]
  rfl

def target (F : Frame j) (hd : 5 ≤ d) :=
  true :: ShortRead.Second.question j.measure (F.question hd).pureTop

def mark (F : Frame j) (hd : 5 ≤ d) (c : Rules) :=
  if F.Fits hd c then false :: target F hd else [true]

def output (F : Frame j) (hd : 5 ≤ d) (c : Rules) (e : ℕ) :=
  match (j.tryLinear hd e).1 with
  | some a => false :: false :: j.encodeReply a
  | none => mark F hd c

def fee (F : Frame j) (hd : 5 ≤ d) (e : ℕ) :=
  (j.tryLinear hd e).2 + if (j.tryLinear hd e).1.isSome then 0 else F.actualFee hd e 0

variable (hd : 5 ≤ d) (he : F.Exact) (S : Ordinary.Exact.Residual c d hd)
    (e : ℕ) (g : Answers F (c.withLinear e))

theorem response_fee (b : (F.question hd).pureTop.Reply) :
    F.actualFee hd e 0 ≤ (F.process hd e b).2 := by
  apply le_trans _ (Nat.le_add_right _ _)
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  unfold TopQuestion.stairRounds
  omega

theorem fee_le :
    fee F hd e ≤ ((S.lower e).expand j F he).localCost g := by
  simp only [fee,Ordinary.Exact.Residual.lower,Query.localCost]
  apply Nat.add_le_add_left
  split
  · exact Nat.zero_le _
  · rename_i no
    split
    · rename_i h
      exact (no (by rw [h]; rfl)).elim
    · split
      · exact (response_fee hd e _).trans (Nat.le_add_right _ _)
      · exact Nat.le_add_right _ _

theorem answer_le (ht : (j.tryLinear hd e).1 = none) (ha : F.Fits hd c) :
    let z : F.Request (c.withLinear e) := ⟨(F.question hd).pureTop,c.accept e j F ha⟩
    (F.process hd e (g z)).2 ≤ ((S.lower e).expand j F he).localCost g := by
  intro z
  simp only [Ordinary.Exact.Residual.lower,Query.localCost]
  apply le_trans _ (Nat.le_add_left _ _)
  split
  · rename_i h
    cases ht.symm.trans h
  · rw [dite_eq_left ha]
    exact Nat.le_add_right _ _

theorem residual_le (ht : (j.tryLinear hd e).1 = none) (ha : ¬ F.Fits hd c) :
    (S.expand j F he ⟨j.obstructed hd ht,ha⟩).localCost (narrow e g) ≤
      ((S.lower e).expand j F he).localCost g := by
  simp only [Ordinary.Exact.Residual.lower,Query.localCost]
  apply le_trans _ (Nat.le_add_left _ _)
  split
  · rename_i h
    cases ht.symm.trans h
  · rw [dite_eq_right ha,Query.localCost]
    exact (Query.reindex_cost (c.widen e j F) g
      (S.expand j F he ⟨j.obstructed hd ht,ha⟩)).symm.le.trans (Nat.le_add_left _ _)

end GI.Quartic.Large.Linear
