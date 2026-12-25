module

public import GITheory.Group.Primitive.TripleOrbit

@[expose] public section

/-!
# Restricting a permutation group to the complement of a fixed set

The setwise stabilizer acts on the remaining letters. The subgroup
fixing the deleted letters pointwise has normal image in this action,
so every restricted permutation preserves its triple equivalence.
-/

namespace GI.Primitive

open Equiv

variable {X : Type*} (H : Subgroup (Perm X)) (S : Set X)

def setwise : Subgroup (Perm X) where
  carrier := {g | g ∈ H ∧ ∀ x, x ∈ S ↔ g x ∈ S}
  one_mem' := ⟨H.one_mem, fun _ => Iff.rfl⟩
  mul_mem' {g h} hg hh :=
    ⟨H.mul_mem hg.1 hh.1, fun x => (hh.2 x).trans (hg.2 (h x))⟩
  inv_mem' {g} hg := by
    refine ⟨H.inv_mem hg.1, ?_⟩
    intro x
    simpa using (hg.2 (g.symm x)).symm

def restrict : setwise H S →* Perm S where
  toFun g := g.val.subtypeEquiv g.property.2
  map_one' := rfl
  map_mul' _ _ := rfl

def outside : Subgroup (setwise H S) where
  carrier := {g | ∀ x, x ∉ S → g.val x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' {g h} hg hh := by
    intro x hx
    exact (congrArg g.val (hh x hx)).trans (hg x hx)
  inv_mem' {g} hg := by
    intro x hx
    exact g.val.symm_apply_eq.mpr (hg x hx).symm

instance outside_normal : (outside H S).Normal where
  conj_mem g hg k x hx := by
    have hk : k.val.symm x ∉ S := by
      intro h
      exact hx (by simpa using (k.property.2 _).mp h)
    exact (congrArg k.val (hg _ hk)).trans (k.val.apply_symm_apply x)

def remaining : Subgroup (Perm S) := (outside H S).map (restrict H S)

variable {H S}

theorem belongs_setwise {g : Perm X} (hg : g ∈ H) (hfix : ∀ x, x ∉ S → g x = x) :
    g ∈ setwise H S := by
  refine ⟨hg, ?_⟩
  intro x
  by_cases hx : x ∈ S
  · refine iff_of_true hx ?_
    by_contra h
    exact h (by rwa [g.injective (hfix (g x) h)])
  · rw [hfix x hx]

theorem mem_remaining {g : Perm S} :
    g ∈ remaining H S ↔ ∃ k : H, (∀ x, x ∉ S → k.val x = x) ∧
      ∀ x : S, k.val x.val = (g x).val := by
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨⟨k.val,k.property.1⟩,hk,fun _ => rfl⟩
  · rintro ⟨k,hk,hg⟩
    exact ⟨⟨k.val, belongs_setwise k.property hk⟩, hk, Perm.ext (fun x => Subtype.ext (hg x))⟩

theorem restrict_conj (k : setwise H S) (g : remaining H S) :
    restrict H S k * g.val * (restrict H S k)⁻¹ ∈ remaining H S := by
  obtain ⟨a, ha, he⟩ := Subgroup.mem_map.mp g.property
  refine ⟨k * a * k⁻¹, (outside_normal H S).conj_mem a ha k, ?_⟩
  rw [map_mul, map_mul, map_inv, he]

theorem restrict_respects (k : setwise H S) : Respects (remaining H S) (restrict H S k) := by
  have h (l : setwise H S) (a b c x y z : S) (hr : orbit3 (remaining H S) a b c x y z) :
      orbit3 (remaining H S) (restrict H S l a) (restrict H S l b) (restrict H S l c)
        (restrict H S l x) (restrict H S l y) (restrict H S l z) := by
    obtain ⟨g,rfl,rfl,rfl⟩ := hr
    refine ⟨⟨_, restrict_conj l g⟩, ?_, ?_, ?_⟩ <;> simp
  intro a b c x y z
  refine ⟨h k _ _ _ _ _ _, ?_⟩
  intro he
  simpa using h k⁻¹ _ _ _ _ _ _ he

theorem setwise_bound [Fintype X] (H : Subgroup (Perm X)) (S : Set X) :
    Nat.card H ≤ 2^(Fintype.card X) * Nat.card (setwise H S) := by
  classical
  let p : H → Set X := fun g => g.val '' S
  rw [← Fintype.card_set]
  apply card_fibers p
  intro Z
  let A := {g // p g = Z}
  rcases isEmpty_or_nonempty A with he | ht
  · rw [Nat.card_eq_zero.mpr (Or.inl he)]
    exact Nat.zero_le _
  let t : A := Classical.choice ht
  have hm (g : A) : t.val.val⁻¹ * g.val.val ∈ setwise H S := by
    refine ⟨H.mul_mem (H.inv_mem t.val.property) g.val.property, ?_⟩
    intro x
    have he : g.val.val '' S = t.val.val '' S := g.property.trans t.property.symm
    have hx := Set.ext_iff.mp he (g.val.val x)
    rw [Set.mem_image, Set.mem_image] at hx
    constructor
    · intro hg
      obtain ⟨y,hy,hy'⟩ := hx.mp ⟨x,hg,rfl⟩
      change t.val.val.symm (g.val.val x) ∈ S
      rwa [← hy', Equiv.symm_apply_apply]
    · intro ht
      obtain ⟨y,hy,hy'⟩ := hx.mpr ⟨_,ht,t.val.val.apply_symm_apply _⟩
      exact g.val.val.injective hy' ▸ hy
  exact Nat.card_le_card_of_injective (fun g : A => (⟨_,hm g⟩ : setwise H S))
    (fun _ _ h => Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val h))))

end GI.Primitive
