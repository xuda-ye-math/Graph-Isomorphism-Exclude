module

public import GITheory.Group.Semisimple.Orders
public import GIReduce.Table.Fixed.Coordinates.Search

@[expose] public section

/-!
# Numbering and recognition with an order test alone

No bound on a generating list occurs in the coordinate construction.
The parameter 0 of Coordinates selects the threshold P^(33+a).
The separate local action estimate is needed only after construction.
-/

namespace GI.Simple

universe u

variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] {d a : ℕ}

theorem ExceptionalOrder.small (h : ExceptionalOrder.{u} d a)
    (hd : EmbedsSym d T) (hna : ¬ NaturalAlternating T) :
    Nat.card T ≤ (Scales.mk d).P ^ sparseExponent a 0 := by
  unfold sparseExponent
  by_cases hl : ProjectiveLinear.{u,0} T
  · exact (hl.small hd).trans (Nat.pow_le_pow_right (Scales.mk d).P_pos (by omega))
  exact (h T hd hna hl).trans (Nat.pow_le_pow_right (Scales.mk d).P_pos (by omega))

theorem ExceptionalAut.small (h : ExceptionalAut.{u} d a)
    (hd : EmbedsSym d T) (hna : ¬ NaturalAlternating T) :
    Nat.card (MulAut T) ≤ (Scales.mk d).P ^ sparseExponent a 0 := by
  unfold sparseExponent
  by_cases hl : ProjectiveLinear.{u,0} T
  · exact (hl.small_aut hd).trans (Nat.pow_le_pow_right (Scales.mk d).P_pos (by omega))
  exact (h T hd hna hl).trans (Nat.pow_le_pow_right (Scales.mk d).P_pos (by omega))

end GI.Simple

namespace GI.Tables.Fixed.Joint.Section.Seed

open GI.Simple GI.Tables.Fixed.Recognition

variable {H : Type} [Group H] {s d a : ℕ} {x : Section d s H} (w : x.Seed)
    (hd : 5 ≤ d) (bound : ExceptionalOrder.{0} d a)
    (h : (Scales.mk d).P ^ sparseExponent a 0 < w.order)

include bound h in
theorem large_order : NaturalAlternating w.T := by
  have : Finite H := Finite.of_injective x.base.action x.base.injective
  rw [w.exact_order] at h
  exact by_contra fun hn => h.not_ge (bound.small (x.embeds w.split w.positive) hn)

def byOrder : Presentation s d w.K w.T where
  domain := x.domain.restrict w.K
  project := x.project.subgroupMap w.K
  onto := x.project.subgroupMap_surjective w.K
  gens := w.groupGens
  generated := inside_generates _ _ _
  short := by
    simp only [groupGens,Tables.inside,List.length_map,List.length_attach]
    exact w.short
  low := w.groupLow
  kernel := w.groupLow_exact
  short_low := by
    simp only [groupLow,Tables.inside,List.length_map,List.length_attach]
    exact x.short_relations
  order := w.order
  exact_order := w.exact_order
  model := by
    obtain ⟨v,hv,⟨f⟩⟩ := w.large_order bound h
    exact ⟨v,w.nine h f,(w.letters hv f).degree hd,⟨f⟩⟩

def identifyOrder (D : Recognition.Finder d) : Coordinates x a 0 × ℕ :=
  if hs : w.order ≤ (Scales.mk d).P ^ sparseExponent a 0 then
    (.numbered w.numbered hs,0)
  else
    let y := w.byOrder hd bound (Nat.lt_of_not_ge hs)
    let u := D.find y
    letI := w.equality
    let z := y.sample u.1
    (.letters (w.letters (le_trans (by decide : 7 ≤ 9) z.size.1) z.recognize),u.2)

end GI.Tables.Fixed.Joint.Section.Seed
