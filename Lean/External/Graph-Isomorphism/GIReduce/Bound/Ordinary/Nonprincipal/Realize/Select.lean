module

public import GITheory.Abelian.Realize.Delta
public import GITheory.Abelian.Realize.SmallSearch
public import GITheory.Table.Fixed.Alternating.Recognize
public import GIReduce.Bound.Height.Rows.Size

@[expose] public section

/-!
# Selecting the exact simple domain

The main recognizer supplies the natural model in degree at least
nine. The two bounded tests cover seven and eight. The remaining
case is certified non-natural before the regular enumeration.
-/

namespace GI.Abelian.Realize.Delta

open GI.Service GI.Height GI.Height.Compute GI.Simple GI.Faithful.Rows
  GI.Tables.Fixed GI.Tables.Fixed.Recognition GI.Tables.Label.Decode

variable {T X : Type} [Group T] [DecidableEq T] [Finite T] [Fintype X] [DecidableEq X]
    [IsSimpleGroup T] [Group.IsPerfect T] (D : Domain T X)
    (s : List T) (hs : listGroup s = ⊤)

def large {v : ℕ} (h : Detect.recognize D s hs = some v) : Delta T := by
  obtain ⟨hv,he⟩ := (Detect.recognize_iff D s hs).mp h
  let mark := locate D s hs (d := v) ⟨v,hv,le_rfl,he⟩
  let z : Sample T v := ⟨s,hs,mark.marker,by
    obtain ⟨e⟩ := he
    exact ⟨v,hv,le_rfl,e,mark.triple v hv le_rfl e⟩⟩
  exact .natural (le_trans (by decide) z.size.1) z.recognize

theorem excluded (h : Detect.recognize D s hs = none)
    (h₇ : SmallAlt.seven.search D s hs = none)
    (h₈ : SmallAlt.eight.search D s hs = none) : ¬ NaturalAlternating T := by
  rintro ⟨v,hv,⟨e⟩⟩
  have hl := (Detect.recognize_none D s hs).mp h
  rw [letters_eq (by omega) e] at hl
  rcases (show v = 7 ∨ v = 8 by omega) with rfl | rfl
  · exact SmallAlt.seven.complete D s hs e h₇
  exact SmallAlt.eight.complete D s hs e h₈

def compute : Delta T :=
  match h : Detect.recognize D s hs with
  | some _ => large D s hs h
  | none =>
    match h₇ : SmallAlt.seven.search D s hs with
    | some e => .natural le_rfl e
    | none =>
      match h₈ : SmallAlt.eight.search D s hs with
      | some e => .natural (by decide) e
      | none =>
        .regular (Numbering.number s (D.order s) hs (SmallAlt.size D s hs).symm)
          (excluded D s hs h h₇ h₈)

variable (z : Delta T)

omit [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] in
theorem degree_le (a : Alphabet T) : z.degree ≤ a.points.length := by
  by_cases hn : NaturalAlternating T
  · obtain ⟨v,hv,⟨e⟩⟩ := hn
    rw [z.natural_degree hv e]
    have hl := letters_eq (by omega) e
    by_cases hu : 9 ≤ v
    · rw [a.large_card (by omega),hl]
    rw [a.small_card (by omega)]
    have hc : 2 * Nat.card T = v.factorial := by
      simpa only [Fintype.card_fin] using model_card
        (show 5 ≤ Fintype.card (Fin v) by rw [Fintype.card_fin]; omega) e
    have hh := Nat.factorial_le hv
    have hg : Nat.factorial 7 = 5040 := by decide
    omega
  have hl : letters T < 9 := by
    by_contra! hv
    exact hn ⟨_,le_trans (by decide : 7 ≤ 9) hv,(letters_mem (by omega : 5 ≤ letters T)).2⟩
  rw [z.regular_degree hn,a.small_card hl]

end GI.Abelian.Realize.Delta
