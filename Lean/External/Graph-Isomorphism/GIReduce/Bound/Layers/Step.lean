module

public import GIReduce.Bound.Layers.Recover

@[expose] public section

/-!
# One descent of the matched pairs

Only a successful upper comparison starts a kernel comparison. The
output list is compressed on the original two permutation domains,
irrespective of the order of the quotient.
-/

namespace GI.Faithful.TopQuestion.AtSlice

open GI.Faithful.Layer GI.FiniteAlgebra.Transport

variable {d : ℕ} {t : TopQuestion d} (B : Slice t.J) {U : Slice t.J}
    (h : B.group ≤ U.group) (z : t.AtSlice U)

def step : t.AtSlice B :=
  match he : z.data.answer with
  | none => ⟨⟨none,z.data.visits⟩,by
      intro y
      refine iff_of_false id ?_
      rintro ⟨hl,hr,hy⟩
      have hq : t.quotient U y.1 = t.quotient U y.2 :=
        congrArg (Wreath.map (Fin t.q) (B.passage U h)) hy
      have := (z.exact y).mpr ⟨hl,hr,hq⟩
      rw [he] at this
      exact this⟩
  | some a =>
    letI := B.eqKernel U h
    let ha : a.solutions ⊆ Layer.matched (t.quotient B) (B.passage U h) := by
      intro y hy
      have hm : y ∈ answers z.data.answer := he.symm ▸ hy
      exact ((z.exact y).mp hm).2.2
    let r := Layer.run _ _ t.faithful t.faithful_injective (B.listing U h) a ha
    ⟨⟨r.answer,z.data.visits+r.visits⟩,by
      intro y
      rw [Layer.run_exact]
      have hq := z.exact y
      rw [he] at hq
      exact ⟨fun ⟨hy,hb⟩ => ⟨(hq.mp hy).1,(hq.mp hy).2.1,hb⟩,
        fun ⟨hl,hr,hb⟩ => ⟨hq.mpr ⟨hl,hr,
          congrArg (Wreath.map (Fin t.q) (B.passage U h)) hb⟩,hb⟩⟩⟩

theorem step_visits :
    (step B h z).data.visits ≤ z.data.visits + 2^(6*t.q) := by
  unfold step
  split
  · exact Nat.le_add_right _ _
  · let _ := B.eqKernel U h
    exact Nat.add_le_add_left
      (Layer.run_visits _ _ t.faithful t.faithful_injective (B.listing U h) _ _) _

theorem step_length {a : GeneratorCoset (t.Source × t.Source)}
    (ha : (step B h z).data.answer = some a) : a.generators.length ≤ (4*t.points)^2 := by
  unfold step at ha
  split at ha
  · contradiction
  · let _ := B.eqKernel U h
    exact Layer.run_length _ _ t.faithful t.faithful_injective (B.listing U h) _ _ ha

theorem step_points :
    (Layer.domain (t.quotient B) (B.passage U h) t.faithful t.faithful_injective
      (B.listing U h)).points.length = t.points + t.points + t.q * B.width U := by
  rw [Layer.domain_length,B.listing_length]

end GI.Faithful.TopQuestion.AtSlice
