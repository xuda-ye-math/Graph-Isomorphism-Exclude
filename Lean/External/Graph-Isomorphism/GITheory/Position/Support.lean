module

public import GITheory.Position.Observation

@[expose] public section

/-!
# Support relative to local pointwise conditions

A slot is inactive when every element acts trivially on its entire local
domain. A singleton domain accounts for the case of no local action.
-/

noncomputable section

namespace GI.Position

variable {S X G H : Type*} [Group S] [Group G] [Group H]

theorem perfect_image [Group.IsPerfect G] (f : G →* H) (hf : Function.Surjective f) :
    Group.IsPerfect H := by
  have he := congrArg (Subgroup.map f) (Group.IsPerfect.commutator_eq_top (G := G))
  rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective f hf] at he
  exact ⟨he⟩

theorem perfect_map (f : G →* H) (K : Subgroup G) [Group.IsPerfect K] :
    Group.IsPerfect (K.map f) :=
  perfect_image _ (f.subgroupMap_surjective K)

structure Slots (S X : Type*) [Group S] where
  idle : X → Subgroup S
  translate : S → Equiv.Perm X
  carry : ∀ (g h : S) (x : X), h ∈ idle x → g*h*g⁻¹ ∈ idle (translate g x)

namespace Slots

variable [Fintype X] (D : Slots S X)

open scoped Classical in
def support (K : Subgroup S) : Finset X := Finset.univ.filter fun x => ¬ K ≤ D.idle x

@[simp] theorem mem_support {K : Subgroup S} {x : X} :
    x ∈ D.support K ↔ ¬ K ≤ D.idle x := by simp [support]

theorem support_mono {K L : Subgroup S} (h : K ≤ L) : D.support K ⊆ D.support L := by
  intro x hx
  exact D.mem_support.mpr fun he => D.mem_support.mp hx (h.trans he)

theorem conj_size (g : S) (K : Subgroup S) :
    (D.support (K.map (MulAut.conj g).toMonoidHom)).card ≤ (D.support K).card := by
  apply Finset.card_le_card_of_injOn (D.translate g).symm _ (D.translate g).symm.injective.injOn
  intro x hx
  apply D.mem_support.mpr
  intro he
  apply D.mem_support.mp hx
  rintro _ ⟨y,hy,rfl⟩
  have hm := D.carry g y ((D.translate g).symm x) (he hy)
  rw [Equiv.apply_symm_apply] at hm
  exact hm

def small (t : ℕ) : Set S :=
  {x | ∃ K : Subgroup S, Group.IsPerfect K ∧ (D.support K).card ≤ t ∧ x ∈ K}

def kernel (t : ℕ) : Subgroup S := Subgroup.closure (D.small t)

theorem small_le {t : ℕ} {K : Subgroup S} (hp : Group.IsPerfect K)
    (hs : (D.support K).card ≤ t) : K ≤ D.kernel t :=
  fun _ hx => Subgroup.subset_closure ⟨K,hp,hs,hx⟩

instance kernel_normal (t : ℕ) : (D.kernel t).Normal := by
  constructor
  intro x hx g
  have h : (D.kernel t).map (MulAut.conj g).toMonoidHom ≤ D.kernel t := by
    rw [kernel, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨y,⟨K,hp,hs,hy⟩,rfl⟩
    exact D.small_le (perfect_map _ K) ((D.conj_size g K).trans hs)
      (Subgroup.mem_map_of_mem _ hy)
  exact h (Subgroup.mem_map_of_mem _ hx)

theorem large_of_not_le {t : ℕ} {K : Subgroup S} (hp : Group.IsPerfect K)
    (h : ¬ K ≤ D.kernel t) : t < (D.support K).card :=
  lt_of_not_ge fun he => h (D.small_le hp he)

end Slots
end GI.Position
