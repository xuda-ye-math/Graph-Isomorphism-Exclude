module

public import GIReduce.Bound.Inflation.Plan
public import GIReduce.Bound.Solvable.Terminal

@[expose] public section

/-!
# Entry and elementary steps in the paired traversal

The terminal action is just the action on positions. An affine step
charges each bisection visit and the actual affine dialogue units.
The same comparison works for the solvable and the general images.
-/

namespace GI.Faithful.Inflated

open GI.Faithful.Layer GI.FiniteAlgebra.Transport

variable {d rate : ℕ} {t : TopQuestion d} {B U : Slice t.J}

def charge (z : t.AtSlice B) (n : ℕ) : t.AtSlice B :=
  ⟨⟨z.data.answer,z.data.visits+n⟩,z.exact⟩

def entry (t : TopQuestion d) (B : Slice t.J) (ht : B.group = ⊤) : t.AtSlice B :=
  let h := show t.J.cover.denominator ≤ B.group by rw [ht]; exact le_top
  let y := t.segment B h
  charge (t.initial B h y.listed_good.1) y.visits

theorem entry_order (hb : t.J.cover.denominator ≤ B.group) (ht : B.group = ⊤) :
    (t.segment B hb).J.order = 1 := by
  rw [TopBase.order_eq]
  change Nat.card (t.J.cover.group ⧸ B.group) = 1
  rw [← Subgroup.index_eq_card,ht,Subgroup.index_top]

theorem entry_visits (ht : B.group = ⊤) :
    (entry t B ht).data.visits ≤ 2^(6*t.q) := by
  let h := show t.J.cover.denominator ≤ B.group by rw [ht]; exact le_top
  change 0 + (t.segment B h).visits ≤ _
  rw [zero_add]
  exact (t.segment B h).visits_q

theorem entry_length (ht : B.group = ⊤) {a : GeneratorCoset (t.Source × t.Source)}
    (ha : (entry t B ht).data.answer = some a) : a.generators.length ≤ t.measure^108 :=
  t.initial_length _ _ (t.segment B _).listed_good ha

variable (h : B.group ≤ U.group) (z : t.AtSlice U)

def reject (he : z.data.answer = none) : t.AtSlice B :=
  ⟨⟨none,z.data.visits⟩,by
    intro y
    refine iff_of_false id ?_
    rintro ⟨hl,hr,hy⟩
    have hq : t.quotient U y.1 = t.quotient U y.2 :=
      congrArg (Wreath.map (Fin t.q) (B.passage U h)) hy
    have hn := (z.exact y).mpr ⟨hl,hr,hq⟩
    rw [he] at hn
    exact hn⟩

variable (leaf : AtOne (t.quotient B) (B.passage U h) rate)

def linear : t.AtSlice B :=
  match he : z.data.answer with
  | none => reject h z he
  | some a =>
    let ha : a.solutions ⊆ Layer.matched (t.quotient B) (B.passage U h) := by
      intro y hy
      have hm : y ∈ answers z.data.answer := he.symm ▸ hy
      exact ((z.exact y).mp hm).2.2
    let r := fixedRun t.pairDomain leaf a ha
    ⟨⟨r.data.answer,z.data.visits+(r.data.visits+r.audit ())⟩,by
      intro y
      rw [fixedRun_exact]
      have hq := z.exact y
      rw [he] at hq
      exact ⟨fun ⟨hy,hb⟩ => ⟨(hq.mp hy).1,(hq.mp hy).2.1,hb⟩,
        fun ⟨hl,hr,hb⟩ => ⟨hq.mpr ⟨hl,hr,
          congrArg (Wreath.map (Fin t.q) (B.passage U h)) hb⟩,hb⟩⟩⟩

theorem linear_visits :
    (linear h z leaf).data.visits ≤ z.data.visits + 2^(6*t.q)*(1+rate) := by
  unfold linear
  split
  · exact Nat.le_add_right _ _
  · apply Nat.add_le_add_left
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (fixedRun _ _ _ _).bound ((fixedRun _ _ _ _).billed.trans
      (Nat.mul_le_mul_right _ (fixedRun _ _ _ _).bound))

theorem linear_length {a : GeneratorCoset (t.Source × t.Source)}
    (ha : (linear h z leaf).data.answer = some a) :
    a.generators.length ≤ t.measure^108 := by
  unfold linear at ha
  split at ha
  · contradiction
  · exact (fixedRun_length t.pairDomain _ _ _ ha).trans
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide)) _).trans t.step_cap)

end GI.Faithful.Inflated
