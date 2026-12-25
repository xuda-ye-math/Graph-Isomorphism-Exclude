module

public import GITheory.Vector.Selection.Select

@[expose] public section

/-!
# A fixed family of block partitions

The family is chosen once, before the recursive calls. It is equivariant
under the original group. Its price is measured using the current
subgroup at each step. In particular the source of a recursive cell
may be a translate of the originally selected set.
-/

namespace GI.Selection

open GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq X] {ρ : RightAction G X}

def Closed (l : List (Site ρ)) : Prop :=
  ∀ v ∈ l, ∀ g : G, ∃ w ∈ l, ∀ i, ∃ j, w.children j = (action ρ).act (v.children i) g

omit [DecidableEq X] in
theorem Closed.append {l r : List (Site ρ)} (hl : Closed l) (hr : Closed r) : Closed (l ++ r) := by
  intro v hv g
  rcases List.mem_append.mp hv with h|h
  · obtain ⟨w,hw,he⟩ := hl v h g
    exact ⟨w,List.mem_append_left _ hw,he⟩
  · obtain ⟨w,hw,he⟩ := hr v h g
    exact ⟨w,List.mem_append_right _ hw,he⟩

variable {l : List (Site ρ)} {K : Subgroup G} {E F : Finset X} {b : ℕ}

theorem Closed.translate (h : Closed l) (he : Stable ρ K E) (hf : ∃ v ∈ l, v.Realizes E F b)
    {F' : Finset X} (hF' : F' ∈ images (action ρ) K F) :
    ∃ w ∈ l, w.Realizes E F' b := by
  obtain ⟨v,hv,S,hs,rfl⟩ := hf
  obtain ⟨g,hg,rfl⟩ := (mem_images _ _ _ _).mp hF'
  obtain ⟨w,hw,hh⟩ := h v hv g
  choose f hmap using hh
  refine ⟨w,hw,S.image f,Finset.card_image_le.trans hs,?_⟩
  ext x
  rw [w.mem_portion,mem_act]
  constructor
  · rintro ⟨hx,j,hj,hjx⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [hmap] at hjx
    obtain ⟨y,hy,rfl⟩ := (mem_act ρ).mp hjx
    have hy' := act_mem ρ hx g⁻¹
    rw [he _ (K.inv_mem hg),ρ.act_inv] at hy'
    exact ⟨y,(v.mem_portion _ _ _).mpr ⟨hy',i,hi,hy⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hy',i,hi,hiy⟩ := (v.mem_portion _ _ _).mp hy
    refine ⟨he g hg ▸ act_mem ρ hy' g,_,Finset.mem_image_of_mem f hi,?_⟩
    rw [hmap]
    exact act_mem _ hiy _

structure Family (ρ : RightAction G X) (d D : ℕ) where
  sites : List (Site ρ)
  closed : Closed sites
  price : ∀ v ∈ sites, Priced d D v
  weight_le : weight sites ≤ 3*D
  ready : ∀ (E : Finset X) (b : ℕ), 0 < b → b ≤ E.card → ∃ v ∈ sites, v.Ready E b

namespace Family

variable {d D : ℕ} (A : Family ρ d D)

noncomputable def potential (K : Subgroup G) := budget d K A.sites

theorem positive (K : Subgroup G) : 0 < A.potential K := budget_pos _ _ _

theorem bounded (K : Subgroup G) : A.potential K ≤ 2^(291*D) := by
  apply (budget_bound d K A.sites A.price).trans
  apply Nat.pow_le_pow_right (by decide)
  have := A.weight_le
  omega

theorem charge [Finite G] {J : Subgroup G} {F' B : Finset X} (hs : J ≤ K)
    (he : Stable ρ K E) (hf : ∃ v ∈ A.sites, v.Realizes E F b)
    (ht : F' ∈ images (action ρ) K F) (hi : F' ⊆ B) (hb : Stable ρ J B) :
    volume (action ρ) K F * A.potential J ≤ D * (Site.quota d b * 2^B.card) * A.potential K := by
  have h := charge_at d K J _ A.price hs he (A.closed.translate he hf ht) hb hi
  rwa [volume,images_of_mem _ _ _ ht] at h

end Family
end GI.Selection
