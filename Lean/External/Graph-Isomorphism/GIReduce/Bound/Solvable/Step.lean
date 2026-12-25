module

public import GIReduce.Bound.Solvable.PairSize

@[expose] public section

/-!
# Mixing the two types of comparisons

Both methods consume a paired coset at the larger denominator and
return the exact coset at the smaller one. A recorded affine profile
is bounded by the visit count times a single fixed rate.
-/

namespace GI.Faithful.TopQuestion

open GI.Faithful.Layer GI.FiniteAlgebra.Transport

variable {d cap rate : ℕ} (t : TopQuestion d)

abbrev Leaves (rate : ℕ) :=
  ∀ B U : Slice t.J, SolvableSection B.group U.group → ∀ v : B.VectorLayer U,
    AtOne (t.quotient B) (B.passage U v.strict.le) rate

structure Profile (rate : ℕ) (B : Slice t.J) where
  result : t.AtSlice B
  audit : Unit → ℕ
  billed : audit () ≤ result.data.visits * rate

namespace Profile

variable {t} (L : t.Leaves rate) (B : Slice t.J) {U : Slice t.J}
    (hs : SolvableSection B.group U.group) (v : B.VectorLayer U)
    (z : t.Profile rate U)

def linear : t.Profile rate B :=
  match he : z.result.data.answer with
  | none =>
    ⟨⟨⟨none,z.result.data.visits⟩,by
      intro y
      refine iff_of_false id ?_
      rintro ⟨hl,hr,hy⟩
      have hq : t.quotient U y.1 = t.quotient U y.2 :=
        congrArg (Wreath.map (Fin t.q) (B.passage U v.strict.le)) hy
      have hn := (z.result.exact y).mpr ⟨hl,hr,hq⟩
      rw [he] at hn
      exact hn⟩,z.audit,z.billed⟩
  | some a =>
    let ha : a.solutions ⊆ Layer.matched (t.quotient B) (B.passage U v.strict.le) := by
      intro y hy
      have hm : y ∈ answers z.result.data.answer := he.symm ▸ hy
      exact ((z.result.exact y).mp hm).2.2
    let r := fixedRun t.pairDomain (L B U hs v) a ha
    ⟨⟨⟨r.data.answer,z.result.data.visits+r.data.visits⟩,by
      intro y
      rw [fixedRun_exact]
      have hq := z.result.exact y
      rw [he] at hq
      exact ⟨fun ⟨hy,hb⟩ => ⟨(hq.mp hy).1,(hq.mp hy).2.1,hb⟩,
        fun ⟨hl,hr,hb⟩ => ⟨hq.mpr ⟨hl,hr,
          congrArg (Wreath.map (Fin t.q) (B.passage U v.strict.le)) hb⟩,hb⟩⟩⟩,
      fun u => z.audit u + r.audit u,by
        change _ + _ ≤ (_ + _) * _
        rw [Nat.add_mul]
        exact Nat.add_le_add z.billed r.billed⟩

theorem linear_visits :
    (linear L B hs v z).result.data.visits ≤ z.result.data.visits + 2^(6*t.q) := by
  unfold linear
  split
  · exact Nat.le_add_right _ _
  · exact Nat.add_le_add_left (fixedRun _ _ _ _).bound _

theorem linear_length {a : GeneratorCoset (t.Source × t.Source)}
    (ha : (linear L B hs v z).result.data.answer = some a) :
    a.generators.length ≤ (4*t.points)^2 := by
  unfold linear at ha
  split at ha
  · contradiction
  · exact (fixedRun_length t.pairDomain _ _ _ ha).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide)) _)

def listed (h : B.group ≤ U.group) : t.Profile rate B :=
  ⟨AtSlice.step B h z.result,z.audit,by
    rw [AtSlice.step]
    split
    · exact z.billed
    · exact z.billed.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩

def descend (h : B.group ≤ U.group) (m : Method cap B U) : t.Profile rate B :=
  match m with
  | .listed _ => listed B z h
  | .linear ha v => linear L B ha v z

theorem descend_visits (h : B.group ≤ U.group) (m : Method cap B U) :
    (descend L B z h m).result.data.visits ≤ z.result.data.visits + 2^(6*t.q) := by
  cases m with
  | listed => exact AtSlice.step_visits _ _ _
  | linear => exact linear_visits _ _ _ _ _

theorem descend_length (h : B.group ≤ U.group) (m : Method cap B U)
    {a : GeneratorCoset (t.Source × t.Source)}
    (ha : (descend L B z h m).result.data.answer = some a) :
    a.generators.length ≤ (4*t.points)^2 := by
  cases m with
  | listed => exact AtSlice.step_length _ _ _ ha
  | linear => exact linear_length _ _ _ _ _ ha

end Profile
end GI.Faithful.TopQuestion
