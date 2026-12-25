module

public import GITheory.LogSquared.Classical.FlagFamily
public import GITheory.Group.Height.Outer.Order.Basic

@[expose] public section

/-!
# Paying for the outer closure via the natural permutation action

A positive number of descent steps already bounds the entire natural
space in terms of the input dimension. The simple quotient is a section
of its permutation group. This avoids separate outer-order calculations
for the two forms.
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Natural Module

variable {G T : Type} [Group G] [Group T] {J : Subgroup (MulAut T)}
    (f : G →* T) (hJ : GI.Simple.inner T ≤ J)

def toInner : G →* J :=
  (MulAut.conj.comp f).codRestrict J (fun g => hJ ⟨f g,rfl⟩)

theorem toInner_map (hf : Function.Surjective f) :
    (toInner f hJ).range.map J.subtype = GI.Simple.inner T := by
  ext a
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨f g,rfl⟩
  rintro ⟨t,rfl⟩
  obtain ⟨g,rfl⟩ := hf t
  exact ⟨toInner f hJ g,⟨g,rfl⟩,rfl⟩

theorem toInner_index [Finite T] (hf : Function.Surjective f) :
    (toInner f hJ).range.index ≤ Nat.card (GI.Simple.Outer T) := by
  have h := Subgroup.index_map_subtype (toInner f hJ).range
  rw [toInner_map f hJ hf,Subgroup.index_eq_card] at h
  exact (Nat.le_mul_of_pos_right _ J.index_pos).trans h.symm.le

theorem natural_volume {a q s t h : ℕ} (hq : 0 < q) (ha : a ≤ q^(2*s))
    (ht : 0 < t) (hd : q^(s*t) ≤ h^4) : a ≤ h^8 := by
  have he : 2*s ≤ s*t*2 := by nlinarith
  refine ha.trans ((Nat.pow_le_pow_right hq he).trans ?_)
  rw [pow_mul q (s*t),show 8 = 4*2 by rfl,pow_mul h]
  exact Nat.pow_le_pow_left hd _

variable {A : Type*} [MulAction G A] [FaithfulSMul G A] [Fintype A]
    [Group.IsPerfect G] [Finite T] [IsSimpleGroup T]

theorem index_budget {c h : ℕ} (ho : GI.Simple.OuterOrder.{0} c) (hf : Function.Surjective f)
    (hb : Fintype.card A ≤ h^8) : (toInner f hJ).range.index ≤ h^(8*c) := by
  have : Group.IsPerfect T := Group.IsPerfect.ofSurjective (f := f) hf
  have hs : IsSection (Equiv.Perm A) T :=
    IsSection.of_maps (MulAction.toPermHom G A) MulAction.toPerm_injective f hf
  rw [pow_mul]
  apply (toInner_index f hJ hf).trans
  exact ho T _ (hs.embedsSym_perm (by rwa [Nat.card_eq_fintype_card]))

end GI.LogSquared.Classical.Twist.Data
