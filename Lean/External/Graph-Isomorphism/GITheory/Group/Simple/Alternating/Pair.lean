module

public import GITheory.Group.Simple.Alternating
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

/-!
# Two three-cycles generating a perfect subgroup

Take two three-cycles meeting in one letter. Their product and the
product with the second cycle reversed are both five-cycles. In any
abelian image these products have orders dividing both three and
five, forcing both generators to have trivial image.
-/

namespace GI.Alternating

open Equiv

private theorem trivial_of_coprime {G : Type*} [Group G] {a : G}
    (h3 : a ^ 3 = 1) (h5 : a ^ 5 = 1) : a = 1 := by
  apply orderOf_eq_one_iff.mp
  exact Nat.dvd_one.mp (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h3)
    (orderOf_dvd_of_pow_eq_one h5))

private theorem abelian_pair {G : Type*} [CommGroup G] {a b : G}
    (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) (h : (a * b) ^ 5 = 1)
    (h' : (a * b⁻¹) ^ 5 = 1) : a = 1 ∧ b = 1 := by
  have he := trivial_of_coprime (show (a * b) ^ 3 = 1 by rw [mul_pow, ha, hb, one_mul]) h
  have he' := trivial_of_coprime (show (a * b⁻¹) ^ 3 = 1 by
    rw [mul_pow, inv_pow, ha, hb, inv_one, one_mul]) h'
  obtain rfl := mul_inv_eq_one.mp he'
  have ha' : a = 1 := by simpa [pow_succ, he] using ha
  exact ⟨ha', ha'⟩

theorem perfect_pair {G : Type*} [Group G] (a b : G)
    (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) (h : (a * b) ^ 5 = 1)
    (h' : (a * b⁻¹) ^ 5 = 1) : Group.IsPerfect (Subgroup.closure ({a, b} : Set G)) := by
  let K := Subgroup.closure ({a, b} : Set G)
  let x : K := ⟨a, Subgroup.subset_closure (by simp)⟩
  let y : K := ⟨b, Subgroup.subset_closure (by simp)⟩
  let q : K →* Group.Abelianization K := Group.Abelianization.of
  have hx : x ^ 3 = 1 := Subtype.ext ha
  have hy : y ^ 3 = 1 := Subtype.ext hb
  have hxy : (x * y) ^ 5 = 1 := Subtype.ext h
  have hxy' : (x * y⁻¹) ^ 5 = 1 := Subtype.ext h'
  have hh := abelian_pair (a := q x) (b := q y)
    (by rw [← map_pow, hx, map_one]) (by rw [← map_pow, hy, map_one])
    (by rw [← map_mul, ← map_pow, hxy, map_one])
    (by rw [← map_inv, ← map_mul, ← map_pow, hxy', map_one])
  change Group.IsPerfect K
  constructor
  rw [← Group.Abelianization.ker_of]
  apply Subgroup.map_injective K.subtype_injective
  rw [Subgroup.map_top, Subgroup.subtype_range]
  apply le_antisymm (Subgroup.map_subtype_le _)
  apply (Subgroup.closure_le _).mpr
  intro z hz
  rcases hz with rfl | (rfl : z = b)
  · exact ⟨x, hh.1, rfl⟩
  · exact ⟨y, hh.2, rfl⟩

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem embedded_support (i : X ↪ Y) (g : Perm X) :
    (Perm.viaEmbeddingHom i g).support = g.support.map i := by
  ext y
  rw [Perm.mem_support, Perm.viaEmbeddingHom_apply, Finset.mem_map]
  by_cases h : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := h
    simp [Perm.viaEmbedding_apply, Perm.mem_support]
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ h]
    exact iff_of_false (fun h' => h' rfl) (fun ⟨x, _, hx⟩ => h ⟨x, hx⟩)

theorem embedded_threeCycle (i : X ↪ Y) {g : Perm X} (hg : g.IsThreeCycle) :
    (Perm.viaEmbeddingHom i g).IsThreeCycle := by
  rw [← card_support_eq_three_iff, embedded_support, Finset.card_map, hg.card_support]

theorem exists_perfect_pair (hx : 5 ≤ Nat.card X) :
    ∃ g h : alternatingGroup X, g.val.IsThreeCycle ∧ h.val.IsThreeCycle ∧
      g * h ≠ h * g ∧ Group.IsPerfect (Subgroup.closure ({g, h} : Set (alternatingGroup X))) := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 5) ≤ Fintype.card X by simpa [Nat.card_eq_fintype_card] using hx)
  let a : Perm (Fin 5) := swap 0 1 * swap 0 2
  let b : Perm (Fin 5) := swap 2 3 * swap 2 4
  have ha : a.IsThreeCycle := Perm.isThreeCycle_swap_mul_swap_same
    (by decide) (by decide) (by decide)
  have hb : b.IsThreeCycle := Perm.isThreeCycle_swap_mul_swap_same
    (by decide) (by decide) (by decide)
  have hab : (a * b) ^ 5 = 1 := by unfold a b; decide
  have hab' : (a * b⁻¹) ^ 5 = 1 := by unfold a b; decide
  have hne : a * b ≠ b * a := by unfold a b; decide
  let f := Perm.viaEmbeddingHom i
  let g : alternatingGroup X := ⟨f a, (embedded_threeCycle i ha).mem_alternatingGroup⟩
  let h : alternatingGroup X := ⟨f b, (embedded_threeCycle i hb).mem_alternatingGroup⟩
  refine ⟨g, h, embedded_threeCycle i ha, embedded_threeCycle i hb, ?_, ?_⟩
  · intro he
    apply hne
    apply Perm.viaEmbeddingHom_injective i
    rw [map_mul _ a b, map_mul _ b a]
    exact congrArg Subtype.val he
  · apply perfect_pair
    · apply Subtype.ext
      change f a ^ 3 = 1
      rw [← map_pow, ← ha.orderOf, pow_orderOf_eq_one, map_one]
    · apply Subtype.ext
      change f b ^ 3 = 1
      rw [← map_pow, ← hb.orderOf, pow_orderOf_eq_one, map_one]
    · apply Subtype.ext
      change (f a * f b) ^ 5 = 1
      rw [← map_mul, ← map_pow, hab, map_one]
    · apply Subtype.ext
      change (f a * (f b)⁻¹) ^ 5 = 1
      rw [← map_inv, ← map_mul, ← map_pow, hab', map_one]

end GI.Alternating
