module

public import GITheory.Bound.Small.OneSide
public import GITheory.Group.Sift.Rebuild

@[expose] public section

/-!
# Testing both relative indices and compressing the lifted answer

The decision procedure for each coset domain uses permutation
membership in the opposite subgroup. It never needs a multiplication
table for the ambient group. A negative answer and a positive answer
both certify completion of one of the searches.
-/

namespace GI.Faithful.Relative

open GI.Sift GI.Tables

variable {G : Type} [Group G] (a b : GeneratorCoset G)

noncomputable def smaller := min (index a b) (index b a)

section

variable [Finite G]

theorem order_le : smaller a b ≤ Nat.card (subgroup a) := by
  apply le_trans (min_le_left _ _)
  rw [← Subgroup.relIndex_bot_left]
  exact Subgroup.relIndex_le_of_le_left bot_le (by
    rw [Subgroup.relIndex_bot_left]
    exact Nat.card_pos.ne')

theorem index_le : smaller a b ≤ (subgroup b).index := by
  apply le_trans (min_le_left _ _)
  rw [← Subgroup.relIndex_top_right]
  exact Subgroup.relIndex_le_of_le_right le_top (by
    rw [Subgroup.relIndex_top_right]
    exact Subgroup.index_ne_zero_of_finite)

end

variable {n : ℕ} [DecidableEq G] (φ : G →* Equiv.Perm (Fin n)) (hφ : Function.Injective φ)

def member := fastMember (RightAction.ofPerm φ) (List.finRange n)

include hφ in
theorem correct : MembershipSpec (member φ) :=
  fastMember_correct _ (by rw [RightAction.toPerm_ofPerm]; exact hφ) _ List.mem_finRange

abbrev known : DecidablePred (· ∈ subgroup a) :=
  fun x => decidable_of_iff (member φ a.generators x = true) (correct φ hφ _ _)

variable (cap : ℕ)

def both :=
  letI := known a φ hφ
  letI := known b φ hφ
  scan a b cap <|> scan b a cap

theorem both_good {r : Option (GeneratorCoset G)} (h : both a b φ hφ cap = some r) :
    Good a b r ∧ smaller a b ≤ cap := by
  let _ := known a φ hφ
  let _ := known b φ hφ
  rcases (Option.orElse_eq_some _ _ _).mp h with hl | ⟨_,hr⟩
  · have he := scan_good a b cap hl
    exact ⟨he.1,min_le_of_left_le he.2.1⟩
  have he := scan_good b a cap hr
  exact ⟨he.1.trans (Set.inter_comm _ _),min_le_of_right_le he.2.1⟩

theorem both_complete [Finite G] (h : smaller a b ≤ cap) :
    ∃ r, both a b φ hφ cap = some r := by
  let _ := known a φ hφ
  let _ := known b φ hφ
  by_cases hl : index a b ≤ cap
  · obtain ⟨r,hr⟩ := scan_complete a b cap hl
    exact ⟨r,(Option.orElse_eq_some _ _ _).mpr (Or.inl hr)⟩
  have he : scan a b cap = none := by
    cases hu : scan a b cap with
    | none => rfl
    | some r => exact False.elim (hl (scan_good _ _ _ hu).2.1)
  obtain ⟨r,hr⟩ := scan_complete b a cap ((min_le_iff.mp h).resolve_left hl)
  exact ⟨r,(Option.orElse_eq_some _ _ _).mpr (Or.inr ⟨he,hr⟩)⟩

def shrink (r : Option (GeneratorCoset G)) :=
  r.map fun z => GeneratorCoset.mk (compressWith (member φ) z.generators) z.rep

def attempt := (both a b φ hφ cap).map (shrink φ)

theorem attempt_good {r : Option (GeneratorCoset G)} (h : attempt a b φ hφ cap = some r) :
    Good a b r ∧ smaller a b ≤ cap ∧
      ∀ z, r = some z → z.generators.length ≤ n ^ 2 := by
  have : Finite G := Finite.of_injective _ hφ
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨he,hc⟩ := both_good _ _ _ _ _ hr
  refine ⟨?_,hc,?_⟩
  · refine Eq.trans ?_ he
    cases r with
    | none => rfl
    | some z =>
      change RightSet (listGroup (compressWith (member φ) z.generators)) z.rep = _
      rw [listGroup_compressWith (correct φ hφ)]
      rfl
  intro z hz
  obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp hz
  simpa only [Nat.card_fin,pow_two] using compressWith_length φ hφ (correct φ hφ) w.generators

theorem failed (h : attempt a b φ hφ cap = none) : cap < smaller a b := by
  have : Finite G := Finite.of_injective _ hφ
  by_contra! hn
  obtain ⟨r,hr⟩ := both_complete a b φ hφ cap hn
  rw [attempt,hr] at h
  contradiction

theorem attempt_iff : (attempt a b φ hφ cap).isSome ↔ smaller a b ≤ cap := by
  cases h : attempt a b φ hφ cap with
  | none => simp [(failed _ _ _ _ _ h).not_ge]
  | some r => simp [(attempt_good _ _ _ _ _ h).2.1]

end GI.Faithful.Relative
