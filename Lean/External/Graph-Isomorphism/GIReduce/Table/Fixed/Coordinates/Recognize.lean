module

public import GIReduce.Table.Fixed.Coordinates.Split
public import GITheory.Table.Fixed.Alternating.Presentation

@[expose] public section

/-!
# Large factors need only a three-cycle

An alternating factor on fewer than nine letters is always below the
numbering threshold. Above it, a single three-cycle in the presented
factor suffices to reconstruct the natural coordinates.
-/

namespace GI.Tables.Fixed.Joint.Section

open GI.Simple GI.Tables.Fixed.Recognition

variable {H : Type} [Group H] {s d a b : ℕ} (x : Section d s H)

def domain : Service.Domain x.U (Fin s) where
  ρ := x.permutation
  faithful := x.faithful
  points := List.finRange s
  covers := List.mem_finRange
  nodup := List.nodup_finRange s

namespace Seed

variable {x} (w : x.Seed)

def groupGens := Tables.inside w.K w.gens w.generated

def groupLow := (Tables.inside x.project.ker x.relations x.kernel_generated).map
  (Subgroup.inclusion w.above)

theorem groupLow_exact :
    listGroup w.groupLow = (x.project.subgroupMap w.K).ker := by
  rw [groupLow,listGroup_map,inside_generates,Subgroup.map_top,Subgroup.inclusion_range,
    Subgroup.ker_subgroupMap w.K x.project]

abbrev equality : DecidableEq w.T :=
  letI : DecidablePred (· ∈ x.B) :=
    fun g => decidable_of_iff (Fibers.member x.base x.factor.lower g = true)
      ((Fibers.member_spec x.base _ _).trans (by rw [x.factor.low]))
  inferInstanceAs (DecidableEq w.T)

variable (hd : 5 ≤ d) (bound : SmallPresentations.{0} d (Scales.mk d).P a b)
    (h : (Scales.mk d).P ^ sparseExponent a b < w.order)

include h in
theorem nine {v : ℕ} (f : w.T ≃* alternatingGroup (Fin v)) : 9 ≤ v := by
  have hc := Nat.card_le_card_of_injective _ ((alternatingGroup (Fin v)).subtype_injective.comp
    f.injective)
  rw [Nat.card_perm,Nat.card_fin] at hc
  by_contra! hn
  have ht := hc.trans (Nat.factorial_le (show v ≤ 8 by omega))
  have hp := Nat.pow_le_pow_left (Scales.mk d).two_le_P 16
  have he : 16 ≤ sparseExponent a b := by unfold sparseExponent; omega
  exact (h.trans_eq w.exact_order).not_ge (ht.trans ((by decide : (8 : ℕ).factorial ≤ 2 ^ 16).trans
    (hp.trans (Nat.pow_le_pow_right (Scales.mk d).P_pos he))))

def presentation : Presentation s d w.K w.T where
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
    obtain ⟨v,hv,⟨f⟩⟩ := w.large bound h
    exact ⟨v,w.nine h f,(w.letters hv f).degree hd,⟨f⟩⟩

def fromHit (t : (w.presentation hd bound h).Hit) : LettersFactor x :=
  letI := w.equality
  let z := (w.presentation hd bound h).sample t
  w.letters (le_trans (by decide : 7 ≤ 9) z.size.1) z.recognize

def identify (D : Finder d) : Coordinates x a b × ℕ :=
  if hs : w.order ≤ (Scales.mk d).P ^ sparseExponent a b then
    (.numbered w.numbered hs,0)
  else
    let w' := w.presentation hd bound (Nat.lt_of_not_ge hs)
    let u := D.find w'
    (.letters (w.fromHit hd bound _ u.1),u.2)

end Seed

end GI.Tables.Fixed.Joint.Section
