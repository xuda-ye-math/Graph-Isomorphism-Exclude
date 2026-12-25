module

public import GITheory.Table.Block.Nilpotent

@[expose] public section

/-!
# Bounding a block image by a base

The images of a base determine each group element. For a regular normal
subgroup, the translates of one point by any generating list give such a
base after the original point is included. These are cardinality proofs.
The image search needs neither the base nor the regular subgroup as input.
-/

namespace GI

theorem Sift.IsBase.card_le {G X : Type*} [Group G] [Finite X] {ρ : RightAction G X}
    {xs : List X} {K : Subgroup G} (h : IsBase ρ xs K) : Nat.card K ≤ Nat.card X ^ xs.length := by
  let f (g : K) (i : Fin xs.length) := ρ.act (xs.get i) g.val
  have hi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply mul_inv_eq_one.mp
    apply h _ (K.mul_mem a.property (K.inv_mem b.property))
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    rw [ρ.act_mul, show ρ.act (xs.get i) a.val = ρ.act (xs.get i) b.val from congrFun he i,
      ρ.act_inv]
  simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective f hi

namespace RightAction

variable {G X : Type*} [Group G] {ρ : RightAction G X} {M : Subgroup G} [M.Normal] {x : X}

theorem FreeAt.base (h : ρ.FreeAt M x) (hf : Function.Injective ρ.toPerm)
    (ht : (ρ.comap M.subtype).Transitive) (s : List M) (hs : listGroup s = ⊤) :
    Sift.IsBase ρ (x :: s.map (fun a => ρ.act x a.val)) ⊤ := by
  intro g _ hg
  have hx := hg x List.mem_cons_self
  apply free_centralizer hf ht x g _ hx
  have hmap : listGroup (s.map M.subtype) = M := by
    rw [listGroup_map, hs, Subgroup.map_top, Subgroup.subtype_range]
  rw [← hmap]
  unfold listGroup
  rw [Subgroup.centralizer_closure]
  apply Subgroup.mem_centralizer_iff.mpr
  intro y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  exact h.commutes a.val a.property g hx (hg _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ha)))

theorem FreeAt.short_base [Finite X] (h : ρ.FreeAt M x) (hf : Function.Injective ρ.toPerm)
    (ht : (ρ.comap M.subtype).Transitive) :
    ∃ xs : List X, Sift.IsBase ρ xs ⊤ ∧ xs.length ≤ Nat.log 2 (Nat.card X) + 1 := by
  have hi : Function.Injective (fun a : M => ρ.act x a.val) :=
    fun a b he => Subtype.ext (h.unique a.property b.property he)
  have := Finite.of_injective _ hi
  obtain ⟨s, hs, hl⟩ := exists_short_generators M
  have hlen := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (hl.trans (Nat.card_le_card_of_injective _ hi))
  refine ⟨_, h.base hf ht s hs, ?_⟩
  simpa only [List.length_cons, List.length_map] using Nat.add_le_add_right hlen 1

end RightAction

namespace Tables.Image

variable {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n))

abbrev faithful := RightAction.ofPerm ρ.toPerm.range.subtype

theorem faithful_injective : Function.Injective (faithful ρ).toPerm := by
  rw [faithful, RightAction.toPerm_ofPerm]
  exact ρ.toPerm.range.subtype_injective

def BaseSize (b : ℕ) :=
  ∃ xs : List (Fin n), Sift.IsBase (faithful ρ) xs ⊤ ∧ xs.length ≤ b

theorem order_of_base {b : ℕ} (hn : 0 < n) (hb : BaseSize ρ b) :
    Nat.card ρ.toPerm.range ≤ n ^ b := by
  obtain ⟨xs, h, hl⟩ := hb
  have he := h.card_le
  rw [Subgroup.card_top, Nat.card_fin] at he
  exact le_trans he (Nat.pow_le_pow_right hn hl)

theorem positive (h : ρ.Primitive) : 0 < n :=
  lt_of_lt_of_le (by decide) (Fin.nontrivial_iff_two_le.mp h.nontrivial)

theorem base_of_abelian (h : ρ.Primitive) (M : Subgroup ρ.toPerm.range)
    [M.Normal] [IsMulCommutative M] (hm : M ≠ ⊥) : BaseSize ρ (Nat.log 2 n + 1) := by
  let x : Fin n := ⟨0, positive ρ h⟩
  have ht := h.range.normal_transitive (faithful_injective ρ) M hm
  have hf := RightAction.free_commutative (faithful_injective ρ) ht x
  simpa only [BaseSize, Nat.card_fin] using hf.short_base (faithful_injective ρ) ht

theorem order_of_abelian (h : ρ.Primitive) (M : Subgroup ρ.toPerm.range)
    [M.Normal] [IsMulCommutative M] (hm : M ≠ ⊥) :
    Nat.card ρ.toPerm.range ≤ n ^ (Nat.log 2 n + 1) :=
  order_of_base ρ (positive ρ h) (base_of_abelian ρ h M hm)

end Tables.Image

end GI
