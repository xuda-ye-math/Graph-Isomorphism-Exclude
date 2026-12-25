module

public import GITheory.Table.Fixed.Count
public import GITheory.Group.Services.Mass
public import GITheory.Table.Block.Order

@[expose] public section

/-!
# Instantiating the visit count with an actual chief series

The abelian orders are read from a single chief series. The product is
the abelian part of that series. The counting statements separate the
group-theoretic bound on this product from all other assumptions.
-/

namespace GI.Tables.Fixed

open GI.ChiefStep
open scoped Classical

variable {G : Type*} [Group G] {U : Subgroup G} {b t : ℕ}

/-- Listed in the order in which the algorithm encounters them, starting
with the smallest nontrivial normal subgroup. -/
noncomputable def orders : {U : Subgroup G} → ChiefSeries G U → List ℕ
  | _, .bot => []
  | _, @ChiefSeries.step _ _ B U _ _ rest _ =>
    orders rest ++ (if IsMulCommutative (sectionGroup B U) then
      [Nat.card (sectionGroup B U)] else [])

variable (c : ChiefSeries G U)

theorem orders_prod : (orders c).prod = c.part true ⊤ := by
  induction c with
  | bot => rfl
  | @step B U _ _ rest h ih =>
    rw [orders, List.prod_append, ih, ChiefSeries.part, top_inf_eq]
    by_cases ha : IsMulCommutative (sectionGroup B U) <;> simp [ha]

theorem orders_length : (orders c).length ≤ c.levels.length := by
  induction c with
  | bot => exact le_rfl
  | @step B U _ _ rest h ih =>
    rw [orders, List.length_append, ChiefSeries.levels, List.length_append]
    apply Nat.add_le_add ih
    split <;> simp

variable [Finite G]

theorem orders_lower : ∀ f ∈ orders c, 2 ≤ f := by
  induction c with
  | bot => exact fun _ h => False.elim (List.not_mem_nil h)
  | @step B U _ _ rest h ih =>
    intro f hf
    rw [orders, List.mem_append] at hf
    rcases hf with hf | hf
    · exact ih _ hf
    split at hf
    · obtain rfl := List.mem_singleton.mp hf
      have := (Subgroup.nontrivial_iff_ne_bot _).mpr h.section_minimal.nontrivial
      exact Finite.one_lt_card
    · contradiction

theorem orders_upper (hm : c.part true ⊤ ≤ b ^ 4) {f : ℕ} (hf : f ∈ orders c) : f ≤ b ^ 4 := by
  have hp : 0 < (orders c).prod := List.prod_pos fun g hg => lt_of_lt_of_le (by decide)
    (orders_lower c g hg)
  exact le_trans (Nat.le_of_dvd hp (List.dvd_prod hf)) ((orders_prod c).le.trans hm)

theorem coefficient_bound (hm : c.part true ⊤ ≤ b ^ 4) : coefficient (orders c) ≤ b ^ 16 :=
  visit_budget (orders_lower c) ((orders_prod c).le.trans hm)

theorem count (hm : c.part true ⊤ ≤ b ^ 4) (ht : 1 ≤ t) (p : Cascade (orders c) t) :
    p.visits ≤ t ^ 2 * b ^ 16 :=
  p.visits_bound ht (orders_lower c) ((orders_prod c).le.trans hm)

theorem length_le {k : ℕ} (h : Nat.card G ≤ 2 ^ k) : c.levels.length ≤ k :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (le_trans c.length_bound ((Subgroup.card_le_card_group U).trans h))

theorem primitive_length {H : Type} [Group H] {d : ℕ} (ρ : RightAction H (Fin b))
    (hd : 5 ≤ d) (hn : d < b) (hc : GammaHat d H) (hp : ρ.Primitive)
    (c : ChiefSeries ρ.toPerm.range ⊤) : c.levels.length ≤ 97 * b :=
  length_le c (Image.large_primitive_order ρ hd hn hc hp)

end GI.Tables.Fixed
