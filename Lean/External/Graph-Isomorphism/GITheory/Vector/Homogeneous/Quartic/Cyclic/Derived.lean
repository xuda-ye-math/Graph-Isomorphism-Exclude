module

public import GITheory.Vector.Homogeneous.Quartic.Cyclic.Growth

@[expose] public section

/-!
# A bounded search in a derived series

Use a Boolean inclusion test to find the last term outside the current
center. The index search can be run on lists in a covering group. The
correctness argument needs only the images of the lists.
-/

namespace GI.Quartic

open Subgroup

def cutoff (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m+1 => if f m then cutoff f m else m

theorem cutoff_spec (f : ℕ → Bool) (h0 : f 0 = false) (m : ℕ) (hm : f m = true) :
    cutoff f m < m ∧ f (cutoff f m) = false ∧ f (cutoff f m + 1) = true := by
  induction m with
  | zero => simp [h0] at hm
  | succ m ih =>
    rw [cutoff]
    split
    · rename_i h
      exact ⟨Nat.lt_succ_of_lt (ih h).1,(ih h).2⟩
    · rename_i h
      exact ⟨Nat.lt_succ_self _,Bool.eq_false_iff.mpr h,hm⟩

variable {G : Type} [Group G] {K : Subgroup G} {E R D : Subgroup K}

def term {Y : Type} [Group Y] (R : Subgroup Y) (j : ℕ) : Subgroup Y :=
  (Subgroup.derivedSeries R j).map R.subtype

theorem term_zero {Y : Type} [Group Y] (R : Subgroup Y) : term R 0 = R := by
  rw [term,Subgroup.derivedSeries_zero,Subgroup.map_top,subtype_range]

theorem term_succ {Y : Type} [Group Y] (R : Subgroup Y) (j : ℕ) :
    term R (j+1) = ⁅term R j,term R j⁆ := by
  rw [term,Subgroup.derivedSeries_succ,map_commutator]
  rfl

theorem term_normal [K.Normal] (h : (R.map K.subtype).Normal) (j : ℕ) :
    ((term R j).map K.subtype).Normal :=
  ambient_characteristic _

theorem term_bound [Finite K] (r : InnerRadical K E R) {m : ℕ} (hm : Nat.card K ≤ 2^m) :
    term R m = ⊥ := by
  rw [term,(isSolvable_iff_at_bound (R.card_le_card_group.trans hm)).mp r.solvable,Subgroup.map_bot]

theorem derived_growth [K.Normal] [Finite K] (s : CoreStage K E)
    (r : InnerRadical K E R) {m : ℕ} (hm : Nat.card K ≤ 2^m)
    (test : ℕ → Bool) (ht : ∀ j, test j = true ↔ term R j ≤ innerCenter E)
    (h0 : test 0 = false) :
    let D := term R (cutoff test m)
    CoreStage K (E ⊔ D) ∧ E < E ⊔ D ∧
      innerCenter E ≤ E ⊔ D ∧
      innerCenter E ≤ centralizer ((E ⊔ D : Subgroup K) : Set K) ∧
      ⁅E ⊔ D,E ⊔ D⁆ ≤ innerCenter E := by
  have he : test m = true := (ht m).mpr ((term_bound r hm).le.trans bot_le)
  obtain ⟨_,h1,h2⟩ := cutoff_spec test h0 m he
  let D := term R (cutoff test m)
  have hc : ⁅D,D⁆ ≤ innerCenter E := (term_succ R _).ge.trans ((ht _).mp h2)
  have hn : ¬ D ≤ innerCenter E := mt (ht _).mpr (Bool.eq_false_iff.mp h1)
  have hd : D ≤ centralizer (E : Set K) := (map_subtype_le _).trans r.inside
  obtain ⟨hf,hl⟩ := s.grow (term_normal r.stable _) hd hc hn
  have : E.Normal := Normal.of_map_subtype s.stable
  have : (innerCenter E).Normal := Normal.of_map_subtype s.center_normal
  exact ⟨hf,hl,inf_le_left.trans le_sup_left,le_centralizer_iff.mpr
    (sup_le (le_centralizer_iff.mp inf_le_right) (hd.trans (centralizer_le inf_le_left))),
    Linear.Core.sup_commutator (le_inf (commutator_le_left _ _) s.central) hc hd⟩

end GI.Quartic
