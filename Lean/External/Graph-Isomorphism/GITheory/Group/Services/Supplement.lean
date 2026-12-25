module

public import GITheory.Group.Services.Normalizer

@[expose] public section

/-!
# A logarithmic descent to a supplement with nilpotent intersection

Search for the first prime for which the normalizer in the current
subgroup is proper. Each strict descent at least halves the order.
The proof is uniform in all choices of Sylow subgroups.
-/

namespace GI.Supplement

variable {G : Type*} [Group G] [DecidableEq (Subgroup G)]
    (K : Subgroup G) (pick : Chooser K) (degree : ℕ)

/-- Check the cover degree plus one candidates, skipping the nonprimes. -/
def first (J : Subgroup G) : Option ℕ :=
  (List.range (degree + 1)).find? fun p => decide (step K pick J p ≠ J)

theorem first_none [Finite G] (hd : Nat.card G ∣ degree.factorial) (J : Subgroup G)
    (he : first K pick degree J = none) : Group.IsNilpotent (K.subgroupOf J) := by
  apply nilpotent_of_fixed K pick degree hd J
  intro p hp
  by_contra hne
  exact List.find?_eq_none.mp he p (List.mem_range.mpr (Nat.lt_succ_of_le hp))
    (decide_eq_true hne)

theorem first_some (J : Subgroup G) {p : ℕ} (he : first K pick degree J = some p) :
    step K pick J p < J :=
  lt_of_le_of_ne (step_le _ _ _ _) (of_decide_eq_true (List.find?_some (p := fun r => decide (step K pick J r ≠ J)) he))

def descend : ℕ → Subgroup G → Subgroup G
  | 0, J => J
  | n + 1, J =>
    match first K pick degree J with
    | none => J
    | some p => descend n (step K pick J p)

variable [Finite G] [K.Normal]

theorem descend_spec (hd : Nat.card G ∣ degree.factorial)
    (n : ℕ) (J : Subgroup G) (hj : Nat.card J < 2 ^ (n + 1)) :
    let L := descend K pick degree n J
    L ≤ J ∧ L ⊔ K = J ⊔ K ∧ Group.IsNilpotent (K.subgroupOf L) := by
  induction n generalizing J with
  | zero =>
    have he : J = ⊥ := by
      by_contra hne
      have hl := subgroup_doubles (bot_lt_iff_ne_bot.mpr hne)
      simp only [Subgroup.card_bot, mul_one] at hl
      exact Nat.not_le.mpr hj hl
    refine ⟨le_rfl, rfl, nilpotent_of_fixed K pick degree hd J ?_⟩
    intro p _
    exact (bot_unique ((step_le K pick J p).trans he.le)).trans he.symm
  | succ n ih =>
    rw [descend]
    split
    · exact ⟨le_rfl, rfl, first_none K pick degree hd J ‹_›⟩
    · rename_i p he
      have hlt := first_some K pick degree J he
      rw [pow_succ'] at hj
      obtain ⟨hle, heq, hn⟩ := ih _ (Nat.lt_of_mul_lt_mul_left
        (lt_of_le_of_lt (subgroup_doubles hlt) hj))
      exact ⟨hle.trans hlt.le, heq.trans (step_sup K pick J p), hn⟩

/-- A supplied upper bound on the order fixes the number of iterations. -/
def run (order : ℕ) : Subgroup G :=
  descend K pick degree (Nat.log 2 order) ⊤

theorem run_spec (hd : Nat.card G ∣ degree.factorial)
    (order : ℕ) (horder : Nat.card G ≤ order) :
    let L := run K pick degree order
    L ⊔ K = ⊤ ∧ Group.IsNilpotent (K ⊓ L : Subgroup G) := by
  have hc : Nat.card (⊤ : Subgroup G) < 2 ^ (Nat.log 2 order + 1) := by
    rw [Subgroup.card_top]
    exact lt_of_le_of_lt horder (Nat.lt_pow_succ_log_self (by decide) _)
  obtain ⟨_, he, hn⟩ := descend_spec K pick degree hd _ ⊤ hc
  let L := run K pick degree order
  refine ⟨he.trans (top_sup_eq K), ?_⟩
  have : Group.IsNilpotent (K.subgroupOf L) := hn
  exact Group.nilpotent_of_mulEquiv
    (((K.subgroupOf L).equivMapOfInjective L.subtype L.subtype_injective).trans
      (MulEquiv.subgroupCongr (Subgroup.subgroupOf_map_subtype K L)))

omit [DecidableEq (Subgroup G)] in
theorem exists_supplement : ∃ L : Subgroup G, L ⊔ K = ⊤ ∧
    Group.IsNilpotent (K ⊓ L : Subgroup G) := by
  classical
  let d := Nat.card G
  let chooseSylow : Chooser K := fun _ _ => Classical.choice Sylow.nonempty
  exact ⟨_, run_spec K chooseSylow d (Nat.dvd_factorial Nat.card_pos le_rfl) d le_rfl⟩

end GI.Supplement
