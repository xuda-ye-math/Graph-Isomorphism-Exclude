module

public import GIReduce.Bound.Ordinary.Perfect.Domain

@[expose] public section

/-!
# Pair cosets in a dialogue

The algorithm carries a raw pair coset. Its validity is a predicate,
so later choices require no proof about outputs received from an
external service. Compression is tracked independently.
-/

namespace GI.Faithful.TopQuestion

open GI.Faithful.Layer GI.FiniteAlgebra.Transport

variable {d : ℕ} (t : TopQuestion d) (U : Slice t.J) (z : t.Pairs)

def Valid : Prop := ∀ y : t.Source × t.Source, y ∈ answers z.answer ↔
  y.1 ∈ t.left.solutions ∧ y.2 ∈ t.right.solutions ∧ t.quotient U y.1 = t.quotient U y.2

def ShortList : Prop := ∀ a, z.answer = some a → a.generators.length ≤ t.measure^108

theorem next_valid {cap : ℕ} (B : Slice t.J) (h : B.group ≤ U.group)
    (m : Method cap B U) (hz : t.Valid U z) :
    t.Valid B (t.nextPair B U h m z) := by
  let w : t.Profile t.affineRate U := ⟨⟨z,hz⟩,fun _ => 0,Nat.zero_le _⟩
  change t.Valid B (t.nextPair B U h m w.result.data)
  rw [t.nextPair_exact]
  exact (Profile.descend t.leaves B w h m).result.exact

theorem next_short {cap : ℕ} (B : Slice t.J) (h : B.group ≤ U.group)
    (m : Method cap B U) : t.ShortList (t.nextPair B U h m z) :=
  fun _ ha => (t.nextPair_length _ _ _ _ _ ha).trans t.step_cap

theorem finish_valid (h : t.Valid (Slice.start t.J) z) :
    t.Good (t.finishPairs z) :=
  AtSlice.finish (t := t) ⟨z,h⟩

end GI.Faithful.TopQuestion

namespace GI.Faithful.Ordinary.Perfect

open GI.Bound GI.Faithful.Layer GI.Simple GI.Faithful.Inflated GI.FiniteAlgebra.Transport

variable {d a : ℕ} (t : TopQuestion d) {B U : Slice t.J} {w : PerfectStep B U}
    (D : w.Action a) (z : t.Pairs) (x : GeneratorCoset (t.Source × t.Source))

def returned (r : (request t D x).Reply) : t.Pairs :=
  ⟨restore (numbered t D) (image t D) x t.faithful t.faithful_injective r,z.visits⟩

theorem returned_short (r : (request t D x).Reply) :
    t.ShortList (returned t D z x r) :=
  fun _ h => (restore_length _ _ _ _ _ _ h).trans ((Nat.pow_le_pow_left
    (show t.points+t.points ≤ 4*t.points by omega) _).trans t.step_cap)

theorem returned_valid (hz : t.Valid U z) (hx : z.answer = some x)
    (r : (request t D x).Reply) (hr : (request t D x).Good r) :
    t.Valid B (returned t D z x r) := by
  intro y
  rw [returned,restore_exact _ _ _ _ _ _ hr]
  have hq := hz y
  rw [hx] at hq
  constructor
  · rintro ⟨hy,he⟩
    obtain ⟨hl,hr,hu⟩ := hq.mp hy
    exact ⟨hl,hr,(image_iff t D hu).mp he⟩
  · rintro ⟨hl,hr,hb⟩
    have hu : t.quotient U y.1 = t.quotient U y.2 :=
      congrArg (Wreath.map (Fin t.q) (B.passage U w.chief.strict.le)) hb
    exact ⟨hq.mpr ⟨hl,hr,hu⟩,(image_iff t D hu).mpr hb⟩

theorem empty_valid (h : B.group ≤ U.group) (hz : t.Valid U z)
    (he : z.answer = none) : t.Valid B z := by
  intro y
  have hn := hz y
  rw [he] at hn ⊢
  refine iff_of_false id ?_
  rintro ⟨hl,hr,hb⟩
  exact hn.mpr ⟨hl,hr,congrArg (Wreath.map (Fin t.q) (B.passage U h)) hb⟩

end GI.Faithful.Ordinary.Perfect
