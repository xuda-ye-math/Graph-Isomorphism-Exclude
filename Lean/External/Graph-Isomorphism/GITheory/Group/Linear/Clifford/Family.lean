module

public import GITheory.Group.Linear.Clifford.Primitive
public import GITheory.Group.Linear.Family.Except

@[expose] public section

/-!
# One possible large factor in a permuted family

In a primitive linear group, one simple constituent suffices to see
all factors of a permuted commuting family. A factor whose guaranteed
quotient order exceeds the size of the space must therefore be unique
and normalized by the ambient group.
-/

namespace GI.Linear.Family

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : Finset ι) (f : ∀ i, G i →* (V ≃ₗ[K] V))

def generated : Subgroup (V ≃ₗ[K] V) :=
  Subgroup.closure {g | ∃ i ∈ s, ∃ a : G i, f i a = g}

def Permuted (b : ι → ℕ) (H : Subgroup (V ≃ₗ[K] V)) : Prop :=
  ∀ g : H, ∀ i ∈ s, ∃ j ∈ s, b j = b i ∧
    ∀ a : G i, ∃ c : G j, g.val * f i a * g.val⁻¹ = f j c

variable {s f} {b : ι → ℕ} {H : Subgroup (V ≃ₗ[K] V)}

theorem mem_generated {i : ι} (hi : i ∈ s) (a : G i) : f i a ∈ generated s f :=
  Subgroup.subset_closure ⟨_,hi,a,rfl⟩

theorem Permuted.normalized (h : Permuted s f b H) :
    Clifford.Normalized (generated s f).subtype H := by
  intro g x
  let ψ := (MulAut.conj g.val).toMonoidHom
  have hle : generated s f ≤ (generated s f).comap ψ := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,hi,a,rfl⟩
    obtain ⟨j,hj,_,hc⟩ := h g i hi
    obtain ⟨c,he⟩ := hc a
    change g.val * f i a * g.val⁻¹ ∈ generated s f
    rw [he]
    exact mem_generated hj _
  exact ⟨⟨_,hle x.property⟩,rfl⟩

theorem Invariant.generated {U : Submodule K V} (hu : Invariant s f U)
    (a : Family.generated s f) : ∀ x ∈ U, a.val x ∈ U := by
  have hm (g : V ≃ₗ[K] V) (hg : g ∈ Family.generated s f) :
      (∀ x ∈ U, g x ∈ U) ∧ (∀ x ∈ U, g⁻¹ x ∈ U) := by
    refine Subgroup.closure_induction (p := fun z _ =>
      (∀ x ∈ U, z x ∈ U) ∧ (∀ x ∈ U, z⁻¹ x ∈ U)) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨i,hi,c,rfl⟩
      rw [← map_inv]
      exact ⟨hu _ hi _,hu _ hi _⟩
    · rw [inv_one]
      exact ⟨fun _ h => h,fun _ h => h⟩
    · intro a b _ _ ha hb
      rw [mul_inv_rev]
      exact ⟨fun _ h => ha.1 _ (hb.1 _ h),fun _ h => hb.2 _ (ha.2 _ h)⟩
    · intro a _ ha
      rw [inv_inv]
      exact ha.symm
  exact (hm _ a.property).1

variable [Finite V]

theorem Permuted.restrict_active (h : Permuted s f b H) (hp : Primitive H)
    (ha : Active s f) {U : Submodule K V} (hu : Invariant s f U) (hb : U ≠ ⊥) :
    Active s hu.restrict := by
  intro i hi he
  apply ha _ hi
  apply MonoidHom.ext
  intro a
  let z : generated s f := ⟨_,mem_generated hi a⟩
  apply h.normalized.detect hp U hu.generated hb z
  intro x hx
  exact (hu.restrict_apply hi a ⟨x,hx⟩).symm.trans
    (congrArg (fun p : G i →* (U ≃ₗ[K] U) => (p a ⟨x,hx⟩).val) he)

theorem Permuted.common (h : Permuted s f b H) (hp : Primitive H) (ha : Active s f) :
    ∃ (U : Submodule K V) (hu : Invariant s f U),
      Active s hu.restrict ∧ Simple s hu.restrict := by
  have := hp.1.nontrivial
  have ht : Invariant s f ⊤ := fun _ _ _ _ _ => Submodule.mem_top
  obtain ⟨U,hu,_,hb,hs⟩ := constituent ht top_ne_bot
  exact ⟨U,hu,h.restrict_active hp ha hu hb,hs⟩

theorem Permuted.large (h : Permuted s f b H) (hp : Primitive H) (ha : Active s f)
    (hc : Commuting s f) (hb : ∀ i, Floor (G i) (b i))
    {i : ι} (hi : i ∈ s) (hl : Nat.card V < b i) :
    Clifford.Normalized (f i) H := by
  obtain ⟨U,hu,ha',hs⟩ := h.common hp ha
  have := ha'.nontrivial hi
  intro g
  obtain ⟨j,hj,he,ht⟩ := h g i hi
  have hji : j = i := by
    by_contra hn
    have hle := Nat.card_le_card_of_injective _ U.subtype_injective
    rcases hs.pair (hu.restrict_commuting hc) hj hi hn with hj'|hi'
    · exact hl.not_ge (he ▸ ((hb j).range _ (ha' _ hj)).trans (hj'.trans hle))
    · exact hl.not_ge (((hb i).range _ (ha' _ hi)).trans (hi'.trans hle))
  subst j
  exact ht

theorem Permuted.product [Finite K] [DecidableEq ι] [∀ i, Group.IsPerfect (G i)]
    (h : Permuted s f b H) (hp : Primitive H) (ha : Active s f)
    (hc : Commuting s f) (hb : ∀ i, Floor (G i) (b i))
    {i : ι} (hi : i ∈ s) (hm : ∀ j ∈ s, b j ≤ b i) :
    ∏ j ∈ s.erase i, b j ≤ Nat.card V ^ 2 := by
  obtain ⟨U,hu,ha',hs⟩ := h.common hp ha
  exact (hs.except ha' (hu.restrict_commuting hc) b hb hi hm).trans
    (Nat.pow_le_pow_left (Nat.card_le_card_of_injective _ U.subtype_injective) _)

end GI.Linear.Family
