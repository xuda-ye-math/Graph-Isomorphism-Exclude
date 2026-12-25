module

public import GIReduce.Bound.LogSquared.Listed.Recover
public import GIReduce.Bound.LogSquared.Cyclic.Step
public import GIReduce.Bound.Layers.Walk
public import GIReduce.Auxiliary.Normalization.Number

@[expose] public section

/-!
# Descending past one listed quotient

The old cover is retained for the lift. Only q copies of the listed
kernel enter the binary comparison, even for a very large denominator.
-/

set_option autoImplicit false
namespace GI.LogSquared.Listed
open GI.Faithful GI.Faithful.Layer GI.FiniteAlgebra.Transport
variable {d cap : ℕ} (t : TopQuestion d) (K : Cyclic.Block)

variable (B U : Slice t.J) (h : B.group ≤ U.group)
    (hq : t.q ≤ cap) (hw : B.width U ≤ cap) (z : t.AtSlice U)

def numbering : Points (B.passage U h) t.q ≃ Fin (t.q * B.width U) :=
  letI := B.eqKernel U h
  let D := B.listing U h
  let L := Auxiliary.Normalization.Number.index D.points D.full D.distinct
  ((Equiv.refl _).prodCongr (L.trans (finCongr (B.listing_length U h)))).trans finProdFinEquiv

def descend : t.AtSlice B :=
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
    let ha : a.solutions ⊆ matched (t.quotient B) (B.passage U h) := by
      intro y hy
      have hm : y ∈ answers z.data.answer := he.symm ▸ hy
      exact ((z.exact y).mp hm).2.2
    let E := numbering t B U h
    let x := ask (t.quotient B) (B.passage U h) E a ha
    have hx : x.n ≤ cap^2 := (Nat.mul_le_mul hq hw).trans_eq (sq cap).symm
    let r := K.solve cap x hx (Filter.small _ _ _)
    ⟨⟨recover _ _ E t.faithful t.faithful_injective a ha r,z.data.visits+1⟩,by
      intro y
      rw [exact_result _ _ E _ _ _ _ (K.valid _ _ _ _)]
      have hy := z.exact y
      rw [he] at hy
      exact ⟨fun ⟨hz,hb⟩ => ⟨(hy.mp hz).1,(hy.mp hz).2.1,hb⟩,
        fun ⟨hl,hr,hb⟩ => ⟨hy.mpr ⟨hl,hr,
          congrArg (Wreath.map (Fin t.q) (B.passage U h)) hb⟩,hb⟩⟩⟩

theorem descend_visits :
    (descend t K B U h hq hw z).data.visits ≤ z.data.visits+1 := by
  unfold descend
  split
  · exact Nat.le_succ _
  exact le_rfl

theorem descend_short {a} (ha : (descend t K B U h hq hw z).data.answer = some a) :
    a.generators.length ≤ (t.points+t.points)^2 := by
  unfold descend at ha
  split at ha
  · contradiction
  exact short _ _ _ _ t.faithful_injective _ _ ha

end GI.LogSquared.Listed
