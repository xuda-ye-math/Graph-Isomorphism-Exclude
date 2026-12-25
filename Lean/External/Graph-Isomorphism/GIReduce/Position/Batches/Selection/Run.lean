module

public import GIReduce.Position.Batches.Selection.Descent

@[expose] public section

/-!
# Unconditional solvable subgroup selection in a position action

The actual computation does not depend on the denominator. There are at
most log₂ |S| strict descents. The subgroup produced has index in every
quotient bounded by its nonabelian factor product. For the support kernel
the residual theorem gives the required single exponential bound.
-/

namespace GI.Position.Batches.Domain

open WreathAction

universe u v
variable {S : Type u} {G X : Type v} {P : Type*}
  [Group S] [Group G] [Fintype X] [Fintype P]
  [DecidableEq S] [DecidableEq G] [DecidableEq X] [DecidableEq P]
  {w : S →* Wreath G X} (R : Domain w P)
  (hw : Function.Injective w) (xs : List X) (hx : ∀ x, x ∈ xs)
  {t : ℕ} (hl : ∀ x, Nat.card (localMap w x).range ≤ 2^t)

def shorten (s : List S) := compressWith (Sift.fastMember R.action R.points) s

def descend : ℕ → List S → List S
  | 0, s => R.shorten s
  | k+1, s =>
    if h : R.isSolvable s then R.shorten s
    else descend k (R.next hw xs hx hl s h)

variable {T : Type u} [Group T] [Finite T] (q : S →* T)

def finished (s l : List S) := Group.IsSolvable (listGroup l) ∧
    l.length ≤ Nat.card P * Nat.card P ∧
    abelianOrder ((listGroup s).map q) ≤ abelianOrder ((listGroup l).map q)

omit [Fintype X] [DecidableEq G] [DecidableEq X] in
theorem shortened (s : List S) (h : Group.IsSolvable (listGroup s)) :
    finished (P := P) q s (R.shorten s) := by
  have he := Sift.fastCompress_correct R.action R.injective R.points R.complete s
  refine ⟨by rw [shorten,he.1]; exact h,he.2,?_⟩
  exact (abelianOrder.congr (MulEquiv.subgroupCongr (congrArg (Subgroup.map q) he.1))).ge

theorem descend_spec (k : ℕ) (s : List S) (h : Nat.card (listGroup s) < 2^(k+1)) :
    finished (P := P) q s (R.descend hw xs hx hl k s) := by
  let _ : Finite S := Finite.of_injective _ R.injective
  induction k generalizing s with
  | zero =>
    let _ : Subsingleton (listGroup s) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact R.shortened q s inferInstance
  | succ k ih =>
    rw [descend]
    split
    · exact R.shortened q s ((R.isSolvable_iff s).mp ‹_›)
    · rename_i hn
      rw [pow_succ'] at h
      obtain ⟨hs,hl',hb⟩ := ih _ (Nat.lt_of_mul_lt_mul_left
        (lt_of_le_of_lt (R.next_smaller hw xs hx hl s hn) h))
      exact ⟨hs,hl',(R.next_bound hw xs hx hl s hn q).trans hb⟩

variable (s : List S) (hs : listGroup s = ⊤)

def solution := R.descend hw xs hx hl (Fintype.card P * Fintype.card P) s

include hs

theorem solution_spec :
    finished (P := P) q s (R.solution hw xs hx hl s) := by
  apply R.descend_spec
  rw [hs,Subgroup.card_top]
  have hc := card_le_degree_pow R.action R.injective
  rw [Nat.card_eq_fintype_card (α := P)] at hc
  exact hc.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem all_quotients [Finite S] (K : Subgroup S) [K.Normal] (c : CompositionChain (S ⧸ K)) :
    (K ⊔ listGroup (R.solution hw xs hx hl s)).index ≤ c.beta := by
  let f := QuotientGroup.mk' K
  let L := listGroup (R.solution hw xs hx hl s)
  have h := (R.solution_spec hw xs hx hl f s hs).2.2
  have hf := QuotientGroup.mk'_surjective K
  have he : (listGroup s).map f = ⊤ := by rw [hs,Subgroup.map_top_of_surjective _ hf]
  have hb := (abelianOrder.congr ((MulEquiv.subgroupCongr he).trans Subgroup.topEquiv)).ge.trans h
  have hn : (L.map f).index ≤ c.beta := by
    apply Nat.le_of_mul_le_mul_right _ (abelianOrder.pos (S ⧸ K))
    rw [beta_mul_abelianOrder]
    exact (Nat.mul_le_mul_left _ (hb.trans (abelianOrder.le _))).trans
      (L.map f).index_mul_card.le
  rw [Subgroup.index_map,show f.ker = K from QuotientGroup.ker_mk' _,
    MonoidHom.range_eq_top.mpr hf,Subgroup.index_top,mul_one,sup_comm] at hn
  exact hn

def select (ht : 0 < t) (hd : Fintype.card X ≤ 2^t)
    (hl : ∀ x, Nat.card (localMap w x).range ≤ 2^t) : Selected w P t :=
  let _ : Finite S := Finite.of_injective _ R.injective
  let h := R.solution_spec hw xs hx hl (MonoidHom.id S) s hs
  ⟨R.solution hw xs hx hl s,h.1,h.2.1,by
    obtain ⟨c⟩ := CompositionChain.exists_for (S ⧸ (slots w).kernel t)
    exact (R.all_quotients hw xs hx hl s hs _ c).trans (residual_bound w ht hd hl c)⟩

end GI.Position.Batches.Domain
