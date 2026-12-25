module

public import GITheory.Auxiliary.Normalization.Change

@[expose] public section

/-!
# Elimination and sign restrictions

A kernel is formed in the current subgroup and then read back in
the initial group. Its relative index is the actual image order.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X : Type*} [Group G] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ} {K L : Subgroup G}

omit [DecidableEq X] in
theorem mapped_index (N : Subgroup K) : (N.map K.subtype).relIndex K = N.index := by
  unfold Subgroup.relIndex Subgroup.subgroupOf
  rw [Subgroup.comap_map_eq_self_of_injective K.subtype_injective]

omit [DecidableEq X] in
theorem image_bound {H : Type*} [Group H] [Finite H] (q : K →* H) :
    (q.ker.map K.subtype).relIndex K ≤ Nat.card H := by
  rw [mapped_index,Subgroup.index_ker]
  exact Nat.card_le_card_of_injective _ q.range.subtype_injective

namespace Focus

variable {f : Frame π s} (u : Focus f)

abbrev action := u.cell.perm u.valid.stable

def discard (h : Nat.card u.action.range ≤ 2^(97*u.cell.size + 2*bits s*u.cell.size)) :
    Branch f := by
  have hd := delete s u.cell.pending.toNat u.valid.pos
  refine u.change _ (Subgroup.map_subtype_le u.action.ker) [] (by simp) (Nat.zero_le _) ?_
    (97*u.cell.size + 2*bits s*u.cell.size) ?_ (by exact (Nat.le_succ _).trans hd)
    (u.cell.cost_pos u.valid.pos s)
  · rintro _ ⟨x,hx,rfl⟩ _ _
    exact (u.cell.perm_one u.valid.stable x).mp (MonoidHom.mem_ker.mp hx)
  · rwa [mapped_index,Subgroup.index_ker]

def small (h : u.cell.size < threshold s) : Branch f := by
  apply u.discard
  have hc := Nat.card_le_card_of_injective _ u.action.range.subtype_injective
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α := ↥u.cell.points),Fintype.card_coe] at hc
  refine hc.trans ((small_bound h).trans (Nat.pow_le_pow_right (by decide) ?_))
  rw [mul_assoc]
  omega

def primitive (h : (RightAction.ofPerm u.action).Primitive)
    (hne : ¬ alternatingGroup u.cell.points ≤ u.action.range) : Branch f := by
  apply u.discard
  have hm := RightAction.primitive_order (RightAction.ofPerm u.action) h (by simpa using hne)
  rw [RightAction.toPerm_ofPerm,Nat.card_eq_fintype_card (α := ↥u.cell.points),
    Fintype.card_coe] at hm
  exact hm.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

def remove (h : ∀ g ∈ f.K, (∀ c ∈ u.keep, c.Fixed π g) → u.cell.Fixed π g) : Branch f :=
  u.change f.K le_rfl [] (by simp) (Nat.zero_le _) (fun g hg h' _ => h g hg h') 0
    (by simp) (Nat.zero_le _) (u.cell.cost_pos u.valid.pos s)

def sign (h : u.cell.pending = true) : Branch f := by
  let q := Perm.sign.comp u.action
  let d : Cell X := ⟨u.cell.points,false⟩
  have hd : d.Valid π s (q.ker.map f.K.subtype) := by
    refine ⟨u.valid.pos,u.valid.cap,u.valid.stable.restrict (Subgroup.map_subtype_le q.ker),?_⟩
    rintro _ _ ⟨⟨_,x,hx,rfl⟩,rfl⟩
    exact Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hx)
  have he : d.cost s + 1 = u.cell.cost s := by
    unfold Cell.cost price
    rw [h]
    simp [d,Cell.size]
  refine u.change _ (Subgroup.map_subtype_le q.ker) [d] (by simpa using hd) (by simp [volume,d,Cell.size])
    (fun g _ _ h' => h' d List.mem_cons_self) 1 ?_ ?_ ?_
  · simpa [Nat.card_eq_fintype_card,Fintype.card_units_int] using image_bound q
  · simp [score,← he,Nat.add_comm]
  · simp [score,← he]

end Focus

end GI.Auxiliary.Normalization
