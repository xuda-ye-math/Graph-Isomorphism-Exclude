module

public import GITheory.Group.Services.Radical

@[expose] public section

/-!
# Listing all minimal normal subgroups in a radical-free group

After extracting one minimal normal subgroup, intersect the search space
with its centralizer. This removes exactly the chosen subgroup from the
remaining candidates and at least halves the size of the search space.
The scan therefore needs at most the binary logarithm of the group order.
-/

namespace GI.ChiefSeries

variable {G : Type*} [Group G]

theorem nonabelian (c : ChiefSeries G ⊤) (hfree : c.intersection = ⊥)
    {M : Subgroup G} [M.Normal] (h : MinimalNormal M) : ¬ IsMulCommutative M := by
  intro ha
  exact h.nontrivial (bot_unique ((c.le_intersection M).trans hfree.le))

variable [DecidableEq (Subgroup G)]

/-- The arguments are the number of remaining steps and the search space. -/
def listAux (c : ChiefSeries G ⊤) : ℕ → Subgroup G → List (Subgroup G)
  | 0, _ => []
  | n + 1, C =>
    if C = ⊥ then [] else
      let M := c.first C
      M :: c.listAux n (C ⊓ Subgroup.centralizer (M : Set G))

theorem listAux_length (c : ChiefSeries G ⊤) (n : ℕ) (C : Subgroup G) :
    (c.listAux n C).length ≤ n := by
  induction n generalizing C with
  | zero => simp [listAux]
  | succ n ih =>
    rw [listAux]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

theorem listAux_spec [Finite G] (c : ChiefSeries G ⊤) (hfree : c.intersection = ⊥)
    (n : ℕ) (C : Subgroup G) [C.Normal] (hc : Nat.card C < 2 ^ (n + 1)) :
    (c.listAux n C).Nodup ∧ ∀ N : Subgroup G,
      N ∈ c.listAux n C ↔ N ≤ C ∧ ∃ _ : N.Normal, MinimalNormal N := by
  induction n generalizing C with
  | zero =>
    have he : C = ⊥ := by
      by_contra hne
      have hl := subgroup_doubles (bot_lt_iff_ne_bot.mpr hne)
      simp only [Subgroup.card_bot, mul_one] at hl
      exact Nat.not_le.mpr hc hl
    rw [listAux]
    refine ⟨List.nodup_nil, fun N => ⟨by simp, ?_⟩⟩
    rintro ⟨hn, _, hm⟩
    exact False.elim (hm.nontrivial (bot_unique (hn.trans he.le)))
  | succ n ih =>
    rw [listAux]
    split
    · rename_i he
      refine ⟨List.nodup_nil, fun N => ⟨by simp, ?_⟩⟩
      rintro ⟨hn, _, hm⟩
      exact False.elim (hm.nontrivial (bot_unique (hn.trans he.le)))
    · rename_i hne
      obtain ⟨hM, hle, hm⟩ := c.find_minimal C hne
      let M := c.first C
      let D := C ⊓ Subgroup.centralizer (M : Set G)
      have hnot : ¬ M ≤ D := fun h => c.nonabelian hfree hm
        (Subgroup.le_centralizer_iff_isMulCommutative.mp (h.trans inf_le_right))
      have hlt : D < C := lt_of_le_not_ge inf_le_left (fun h => hnot (hle.trans h))
      have hd : Nat.card D < 2 ^ (n + 1) := by
        rw [pow_succ'] at hc
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (subgroup_doubles hlt) hc)
      obtain ⟨hnodup, hs⟩ := ih D hd
      refine ⟨List.nodup_cons.mpr ⟨fun h => hnot ((hs M).mp h).1, hnodup⟩, ?_⟩
      intro N
      change N ∈ M :: c.listAux n D ↔ _
      rw [List.mem_cons, hs]
      constructor
      · rintro (rfl | ⟨h, hn⟩)
        · exact ⟨hle, hM, hm⟩
        · exact ⟨h.trans hlt.le, hn⟩
      · rintro ⟨h, hn, hm'⟩
        by_cases he : N = M
        · exact Or.inl he
        · exact Or.inr ⟨le_inf h (hm'.distinct_centralize hm he), hn, hm'⟩

/-- An order bound is enough to choose the iteration budget. -/
def listMinimal (c : ChiefSeries G ⊤) (order : ℕ) : List (Subgroup G) :=
  c.listAux (Nat.log 2 order) ⊤

theorem listMinimal_spec [Finite G] (c : ChiefSeries G ⊤) (hfree : c.intersection = ⊥)
    (order : ℕ) (horder : Nat.card G ≤ order) :
    (c.listMinimal order).length ≤ Nat.log 2 order ∧ (c.listMinimal order).Nodup ∧
    ∀ N : Subgroup G, N ∈ c.listMinimal order ↔ ∃ _ : N.Normal, MinimalNormal N := by
  have hc : Nat.card (⊤ : Subgroup G) < 2 ^ (Nat.log 2 order + 1) := by
    rw [Subgroup.card_top]
    exact lt_of_le_of_lt horder (Nat.lt_pow_succ_log_self (by decide) _)
  obtain ⟨hn, hs⟩ := c.listAux_spec hfree _ ⊤ hc
  exact ⟨c.listAux_length _ _, hn, fun N => (hs N).trans (and_iff_right le_top)⟩

end GI.ChiefSeries
