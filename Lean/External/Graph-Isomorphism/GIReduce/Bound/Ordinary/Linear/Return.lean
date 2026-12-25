module

public import GIReduce.Bound.Ordinary.Linear.Agreement

@[expose] public section

/-!
# A total return step on untrusted pairs

Each comparison discards a pair which fails the agreement test.
For an exact input the result is definitionally the same calculation
as the certified profile. The visit and length bounds hold even if
an external service supplies a bad answer.
-/

namespace GI.Faithful.TopQuestion

open GI.Faithful.Layer GI.FiniteAlgebra.Transport

variable {d cap : ℕ} (t : TopQuestion d) (B U : Slice t.J) (h : B.group ≤ U.group)
    (m : Method cap B U)

def nextPair (h : B.group ≤ U.group) (m : Method cap B U) (z : t.Pairs) : t.Pairs :=
  match z.answer with
  | none => ⟨none,z.visits⟩
  | some a =>
    if ha : t.agrees U a then
      match m with
      | .listed _ =>
        letI := B.eqKernel U h
        let r := Layer.run _ _ t.faithful t.faithful_injective (B.listing U h) a
          (show a.solutions ⊆ Layer.matched (t.quotient B) (B.passage U h) from fun _ hy => ha _ hy)
        ⟨r.answer,z.visits+r.visits⟩
      | .linear hs v =>
        let r := fixedRun t.pairDomain (t.leaves B U hs v) a fun _ hy => ha _ hy
        ⟨r.data.answer,z.visits+r.data.visits⟩
    else ⟨none,z.visits⟩

theorem nextPair_exact (z : t.Profile t.affineRate U) :
    t.nextPair B U h m z.result.data = (Profile.descend t.leaves B z h m).result.data := by
  cases m with
  | listed =>
    simp only [nextPair,Profile.descend,Profile.listed,AtSlice.step]
    split
    · rename_i hn
      split
      · rfl
      · rename_i hb
        exact False.elim (Option.some_ne_none _ (hb.symm.trans hn))
    · rename_i a ha
      simp only [dite_eq_left (agree_exact z.result ha)]
      split
      · rename_i hn
        exact False.elim (Option.some_ne_none _ (ha.symm.trans hn))
      · rename_i b hb
        obtain rfl := Option.some.inj (ha.symm.trans hb)
        rfl
  | linear =>
    simp only [nextPair,Profile.descend,Profile.linear]
    split
    · rename_i hn
      split
      · rfl
      · rename_i hb
        exact False.elim (Option.some_ne_none _ (hb.symm.trans hn))
    · rename_i a ha
      simp only [dite_eq_left (agree_exact z.result ha)]
      split
      · rename_i hn
        exact False.elim (Option.some_ne_none _ (ha.symm.trans hn))
      · rename_i b hb
        obtain rfl := Option.some.inj (ha.symm.trans hb)
        rfl

theorem nextPair_visits (z : t.Pairs) :
    (t.nextPair B U h m z).visits ≤ z.visits + 2^(6*t.q) := by
  unfold nextPair
  split
  · exact Nat.le_add_right _ _
  split
  · split
    · let _ := B.eqKernel U h
      exact Nat.add_le_add_left
        (Layer.run_visits _ _ t.faithful t.faithful_injective (B.listing U h) _ _) _
    · exact Nat.add_le_add_left (fixedRun _ _ _ _).bound _
  · exact Nat.le_add_right _ _

theorem nextPair_length (z : t.Pairs) {a : GeneratorCoset (t.Source × t.Source)}
    (ha : (t.nextPair B U h m z).answer = some a) :
    a.generators.length ≤ (4*t.points)^2 := by
  unfold nextPair at ha
  split at ha
  · contradiction
  split at ha
  · split at ha
    · let _ := B.eqKernel U h
      exact Layer.run_length _ _ t.faithful t.faithful_injective (B.listing U h) _ _ ha
    · exact (fixedRun_length t.pairDomain _ _ _ ha).trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide)) _)
  · contradiction

end GI.Faithful.TopQuestion
