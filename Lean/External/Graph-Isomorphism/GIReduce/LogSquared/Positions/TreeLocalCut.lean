module

public import GIReduce.LogSquared.Positions.TreeLocalSweep

@[expose] public section

/-! # Apply bounded normalizer descent only to the supported part of the join -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.LocalGap

open Subgroup
variable {G I Q : Type} [Group G] [Group Q] {T : I → Type} [∀ i, Group (T i)]
    (A : Named G I) (π : G →* Q) (f : ∀ i, G →* T i)

open GI.Supplement
variable [Fintype I] (t : ℕ) (B : Finset I)

theorem descend_cut [Finite G] [DecidableEq (Subgroup G)]
    (pick : Chooser (part A π f t B)) {d n : ℕ}
    (hd : Nat.card G ∣ d.factorial) (hn : Nat.card G < 2^(n+1)) (J : Subgroup G) :
    Cut A π f t B J (descend (part A π f t B) pick d n J) := by
  let K := part A π f t B
  let L := descend K pick d n J
  obtain ⟨hle,hs,hp⟩ := descend_spec K pick d hd n J
    (J.card_le_card_group.trans_lt hn)
  refine ⟨hle,hs,?_⟩
  have _ : Group.IsNilpotent (K.subgroupOf L) := hp
  have _ : Group.IsNilpotent (K ⊓ L : Subgroup G) :=
    Group.nilpotent_of_mulEquiv
      (((K.subgroupOf L).equivMapOfInjective L.subtype L.subtype_injective).trans
        (MulEquiv.subgroupCongr (Subgroup.subgroupOf_map_subtype K L)))
  exact inferInstanceAs (Group.IsSolvable (K ⊓ L : Subgroup G))

theorem index [Finite G] {K L J : Subgroup G} [K.Normal] (hl : L ≤ J)
    (hs : L ⊔ K = J ⊔ K) : L.relIndex J ≤ Nat.card K := by
  have e : K.relIndex L = K.relIndex J := by
    rw [← relIndex_sup_right L K,hs,relIndex_sup_right]
  apply le_of_mul_le_mul_right _ (Nat.card_pos (α := L))
  have h := L.relIndex_mul_card J
  rw [inf_eq_left.mpr hl] at h
  rw [h,← K.relIndex_mul_card J, Nat.mul_comm (Nat.card K)]
  exact Nat.mul_le_mul ((e.ge).trans (Nat.le_of_dvd Nat.card_pos (K.subgroupOf L).index_dvd_card))
    (card_le_of_le inf_le_left)

end GI.LogSquared.Positions.Mixed.Passive.LocalGap
end
