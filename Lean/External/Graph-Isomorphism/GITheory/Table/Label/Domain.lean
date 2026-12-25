module

public import GITheory.Table.Label.Scheme
public import GITheory.Table.Subset.Basic
public import GITheory.Group.Simple.PointLifts

@[expose] public section

/-!
# Active points and a common restriction

The lower subgroup M identifies the labels. The upper subgroup K tests
their common restriction. The auxiliary subgroup T can be the pointwise
stabilizer of the common domain. Then K = T M, M normalizes T, and
elements of T fixing every active point belong to M. These facts suffice
to propagate both kinds of split, including cases with a kernel.
-/

namespace GI.Tables.Label

variable {H : Type} [Group H] {n : ℕ} {ρ : RightAction H (Fin n)}
    {A B : Finset (Fin n)} {M K T P : Subgroup H}

def Preserves (ρ : RightAction H (Fin n)) (M : Subgroup H) (A : Finset (Fin n)) :=
  M ≤ (Subset.action ρ).stabilizer A

theorem Preserves.act_mem (h : Preserves ρ M A) {x : Fin n} (hx : x ∈ A) {g : H} (hg : g ∈ M) :
    ρ.act x g ∈ A := by
  have he : (Subset.action ρ).act A g = A := h hg
  exact he ▸ Subset.act_mem ρ hx g

theorem preserves_of_act (h : ∀ g ∈ M, ∀ x ∈ A, ρ.act x g ∈ A) : Preserves ρ M A := by
  intro g hg
  rw [RightAction.mem_stabilizer]
  apply Finset.eq_of_subset_of_card_le _ (Subset.card_act _ _ _).ge
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (Subset.mem_act ρ).mp hy
  exact h _ hg _ hx

theorem preserves_of_fixed (h : M ≤ ρ.atPoints A) : Preserves ρ M A :=
  preserves_of_act fun g hg x hx => ((ρ.mem_atPoints A g).mp (h hg) x hx).symm ▸ hx

theorem Preserves.sdiff (h : Preserves ρ M A) (hb : Preserves ρ M B) : Preserves ρ M (A \ B) := by
  apply preserves_of_act
  intro g hg x hx
  obtain ⟨ha,hx⟩ := Finset.mem_sdiff.mp hx
  refine Finset.mem_sdiff.mpr ⟨h.act_mem ha hg, fun he => hx ?_⟩
  simpa only [ρ.act_inv] using hb.act_mem he (M.inv_mem hg)

theorem Preserves.normalizes (h : Preserves ρ M A) :
    M ≤ Subgroup.normalizer (ρ.atPoints A : Set H) := by
  rw [Subgroup.le_normalizer_iff]
  intro g hg y hy
  rw [ρ.mem_atPoints] at hy ⊢
  intro x hx
  rw [ρ.act_mul,ρ.act_mul,hy _ (h.act_mem hx hg),ρ.act_inv]

structure Domain (ρ : RightAction H (Fin n)) (A : Finset (Fin n)) (M K T : Subgroup H) : Prop where
  stable : Preserves ρ M A
  normalize : M ≤ Subgroup.normalizer (T : Set H)
  upper : K = T ⊔ M
  lower : T ⊓ ρ.atPoints A ≤ M

namespace Domain

variable (h : Domain ρ A M K T)

include h

theorem below : M ≤ K := h.upper.symm ▸ le_sup_right

theorem decompose {g : H} (hg : g ∈ K) : ∃ t ∈ T, ∃ m ∈ M, t * m = g := by
  rw [h.upper] at hg
  change g ∈ (↑(T ⊔ M) : Set H) at hg
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ h.normalize] at hg
  exact hg

theorem reduce (hp : P ≤ M) (ht : T ⊓ ρ.atPoints A ≤ P) : Domain ρ A P (T ⊔ P) T :=
  ⟨hp.trans h.stable, hp.trans h.normalize, rfl, ht⟩

theorem reaches (P : Subgroup H) : Reaches M K (T ⊔ P) := by
  intro g hg
  obtain ⟨t,ht,m,hm,rfl⟩ := h.decompose hg
  refine ⟨m,hm,?_⟩
  rw [Same,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
  exact (show T ≤ T ⊔ P from le_sup_left) (T.inv_mem ht)

theorem detect (hm : M ≤ ρ.atPoints A) : K ⊓ ρ.atPoints A ≤ M := by
  rintro g ⟨hg,hg'⟩
  obtain ⟨t,ht,m,hm',rfl⟩ := h.decompose hg
  exact M.mul_mem (h.lower ⟨ht,((ρ.atPoints A).mul_mem_cancel_right (hm hm')).mp hg'⟩) hm'

end Domain

end GI.Tables.Label
