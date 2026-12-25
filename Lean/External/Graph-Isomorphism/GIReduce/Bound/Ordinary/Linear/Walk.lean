module

public import GIReduce.Bound.Ordinary.Linear.Route

@[expose] public section

/-!
# Returning from a prescribed quotient

The executable walk only sees raw pairs. A separate profile proves
that it agrees with certified descent for every exact top reply.
-/

namespace GI.Faithful.TopQuestion

open GI.Faithful.Layer

variable {d cap : ℕ} (t : TopQuestion d) {T B : Slice t.J}

def carry : {B : Slice t.J} → Stairs cap T B → t.Pairs → t.Pairs
  | _, .done _ _, z => z
  | _, .stop _ _ _ _, z => z
  | _, .step B w m next, z => t.nextPair B w.upper w.strict.le m (carry next z)

def checked : {B : Slice t.J} → (P : Stairs cap T B) →
    t.Profile t.affineRate P.last → t.Profile t.affineRate B
  | _, .done _ _, z => z
  | _, .stop _ _ _ _, z => z
  | _, .step B w m next, z => Profile.descend t.leaves B (checked next z) w.strict.le m

variable (P : Stairs cap T B)

theorem carry_exact (z : t.Profile t.affineRate P.last) :
    t.carry P z.result.data = (t.checked P z).result.data := by
  induction P with
  | done | stop => rfl
  | step B w m next ih =>
    exact (congrArg (t.nextPair B w.upper w.strict.le m) (ih z)).trans
      (t.nextPair_exact _ _ _ _ (t.checked next z))

theorem carry_visits (z : t.Pairs) :
    (t.carry P z).visits ≤ z.visits + P.levels * 2^(6*t.q) := by
  induction P with
  | done | stop => exact Nat.le_add_right _ _
  | step B w m next ih =>
    rw [carry,Stairs.levels,Nat.succ_mul,← Nat.add_assoc]
    exact (t.nextPair_visits _ _ _ _ _).trans (Nat.add_le_add_right ih _)

theorem carry_length (z : t.Pairs)
    (h : ∀ a, z.answer = some a → a.generators.length ≤ t.measure^108)
    {a : GeneratorCoset (t.Source × t.Source)}
    (ha : (t.carry P z).answer = some a) :
    a.generators.length ≤ t.measure^108 := by
  cases P with
  | done | stop => exact h _ ha
  | step B w m next =>
    exact (t.nextPair_length B w.upper w.strict.le m (t.carry next z) ha).trans t.step_cap

abbrev before (P : Stairs cap T (.start t.J)) := t.segment P.last P.ascending

variable (p : Stairs cap T (.start t.J))

def fromTop (r : (t.before p).Reply) : t.Pairs := t.carry p (t.recoverAt _ p.ascending r)

theorem fromTop_good {r : (t.before p).Reply} (h : (t.before p).Exact r) :
    t.Good (t.finishPairs (t.fromTop p r)) := by
  let u : t.Profile t.affineRate p.last := ⟨t.initial _ p.ascending h,fun _ => 0,Nat.zero_le _⟩
  change t.Good (t.finishPairs (t.carry p u.result.data))
  rw [t.carry_exact]
  exact (t.checked p u).result.finish

theorem fromTop_visits (r : (t.before p).Reply) :
    (t.fromTop p r).visits ≤ p.levels * 2^(6*t.q) := by
  exact (t.carry_visits p (t.recoverAt _ p.ascending r)).trans (Nat.zero_add _).le

end GI.Faithful.TopQuestion
