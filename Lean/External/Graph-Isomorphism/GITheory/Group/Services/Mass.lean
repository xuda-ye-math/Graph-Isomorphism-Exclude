module

public import GITheory.Group.Services.Solvable
public import GITheory.Group.Services.Subnormal

@[expose] public section

/-!
# Counting the nonabelian layers met by a subgroup

Intersect a subgroup with a fixed chief series. Split the product of the
resulting section orders according to whether the ambient chief factor
is abelian. Both products are monotone under inclusion. A subnormal
subgroup with abelian quotient has the same images as its kernel on
the nonabelian layers, because these images are perfect.
-/

namespace GI

variable {G : Type*} [Group G] {B U : Subgroup G}

namespace ChiefStep

variable [B.Normal] [U.Normal]

theorem card_layer (h : ChiefStep B U) (K : Subgroup G) :
    Nat.card (K ⊓ B : Subgroup G) * Nat.card (sectionGroup B (K ⊓ U)) =
      Nat.card (K ⊓ U : Subgroup G) := by
  let A := K ⊓ U
  let q := QuotientGroup.mk' B
  let f := q.subgroupMap A
  have hk : Nat.card f.ker = Nat.card (K ⊓ B : Subgroup G) := by
    rw [← Subgroup.card_map_of_injective (K := f.ker) A.subtype_injective]
    change Nat.card (((q.subgroupMap A).ker).map A.subtype) = _
    rw [Subgroup.ker_subgroupMap, Subgroup.subgroupOf_map_subtype,
      show q.ker = B from QuotientGroup.ker_mk' _]
    have he : B ⊓ A = K ⊓ B := le_antisymm
      (le_inf (inf_le_right.trans inf_le_left) inf_le_left)
      (le_inf inf_le_right (inf_le_inf_left _ h.strict.le))
    rw [he]
  have he := QuotientGroup.quotientKerEquivOfSurjective f (q.subgroupMap_surjective A)
  rw [← hk, ← Nat.card_congr he.toEquiv, ← Subgroup.index_eq_card]
  exact f.ker.card_mul_index

theorem image_eq_of_abelian [Finite G] (h : ChiefStep B U)
    (hna : ¬ IsMulCommutative (sectionGroup B U)) {K L : Subgroup G}
    (hk : K.IsSubnormal) (hle : L ≤ K) (hab : ⁅K, K⁆ ≤ L) :
    sectionGroup B (K ⊓ U) = sectionGroup B (L ⊓ U) := by
  have := h.perfect_image hna hk
  refine le_antisymm ?_ (Subgroup.map_mono (inf_le_inf_right _ hle))
  rw [← Subgroup.commutator_eq_self (H := sectionGroup B (K ⊓ U))]
  unfold sectionGroup
  rw [← Subgroup.map_commutator]
  exact Subgroup.map_mono (le_inf ((Subgroup.commutator_mono inf_le_left inf_le_left).trans hab)
    ((Subgroup.commutator_le_self _).trans inf_le_right))

end ChiefStep

namespace ChiefSeries

open ChiefStep
open scoped Classical

/-- Order contributed by layers of the requested kind. -/
noncomputable def part (abelian : Bool) (K : Subgroup G) :
    {U : Subgroup G} → ChiefSeries G U → ℕ
  | _, .bot => 1
  | _, @step _ _ B U _ _ rest _ =>
    rest.part abelian K *
      (if decide (IsMulCommutative (sectionGroup B U)) = abelian then
        Nat.card (sectionGroup B (K ⊓ U)) else 1)

theorem part_mul (c : ChiefSeries G U) (K : Subgroup G) :
    c.part false K * c.part true K = Nat.card (K ⊓ U : Subgroup G) := by
  induction c with
  | bot => simp [part]
  | @step B U _ _ rest h ih =>
    rw [part, part, mul_mul_mul_comm, ih]
    cases decide (IsMulCommutative (sectionGroup B U)) <;> simpa using h.card_layer K

theorem part_mono [Finite G] (c : ChiefSeries G U) (a : Bool) {L K : Subgroup G}
    (hle : L ≤ K) : c.part a L ≤ c.part a K := by
  induction c with
  | bot => exact le_rfl
  | step rest _ ih =>
    rw [part, part]
    apply Nat.mul_le_mul ih
    split
    · exact Subgroup.card_le_of_le (Subgroup.map_mono (inf_le_inf_right _ hle))
    · exact le_rfl

theorem part_top (c : ChiefSeries G U) : c.part false ⊤ = c.cost := by
  induction c with
  | bot => rfl
  | @step B U _ _ rest h ih =>
    rw [part, cost, ih, price, top_inf_eq]
    by_cases ha : IsMulCommutative (sectionGroup B U) <;> simp [ha]

theorem part_eq_of_abelian [Finite G] (c : ChiefSeries G U) {K L : Subgroup G}
    (hk : K.IsSubnormal) (hle : L ≤ K) (hab : ⁅K, K⁆ ≤ L) :
    c.part false K = c.part false L := by
  induction c with
  | bot => rfl
  | @step B U _ _ rest h ih =>
    rw [part, part, ih]
    by_cases ha : IsMulCommutative (sectionGroup B U)
    · simp [ha]
    · rw [h.image_eq_of_abelian ha hk hle hab]

theorem part_ratio [Finite G] (c : ChiefSeries G ⊤) {L K : Subgroup G} (hle : L ≤ K)
    (n : ℕ) (hn : Nat.card K = Nat.card L * n) :
    c.part false K ≤ c.part false L * n := by
  have hc (H : Subgroup G) : c.part false H * c.part true H = Nat.card H := by
    simpa only [inf_top_eq] using c.part_mul H
  have hp : 0 < c.part true K := Nat.pos_of_ne_zero fun he =>
    (Nat.card_pos (α := K)).ne' ((hc K).symm.trans (by rw [he, mul_zero]))
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [hc, hn, ← hc L, mul_right_comm]
  exact Nat.mul_le_mul_left _ (c.part_mono true hle)

end ChiefSeries

end GI
