module

public import GITheory.Position.Lift

@[expose] public section

/-!
# Every nontrivial observation of the lift detects the full step

The kernel containment holds on the entire node stabilizer. Thus the
relative index in the node action is exactly the order of the simple
factor, including when several nodes observe the same factor.
-/

namespace GI.Position

open scoped commutatorElement

variable {G T Q : Type*} [Group G] [Group T] [Group Q]

theorem observed_index {p : G →* T} (hp : Function.Surjective p) {q : G →* Q}
    (h : q.ker ≤ p.ker) : (p.ker.map q).relIndex q.range = Nat.card T := by
  rw [← Subgroup.map_top, Subgroup.relIndex_map_map, sup_eq_left.mpr h, top_sup_eq,
    Subgroup.relIndex_top_right, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hp,
    Subgroup.card_top]

theorem observed_order {p : G →* T} (hp : Function.Surjective p) {q : G →* Q}
    (h : q.ker ≤ p.ker) : Nat.card (p.ker.map q) * Nat.card T = Nat.card q.range := by
  rw [← observed_index hp h, ← Subgroup.relIndex_bot_left, ← Subgroup.relIndex_bot_left q.range,
    Subgroup.relIndex_mul_relIndex _ _ _ bot_le (p.ker.map_le_range q)]

namespace Lift

variable [Finite G] [IsSimpleGroup T] [Group.IsPerfect T] {p : G →* T} (L : Lift p)

theorem detects (q : L.J →* Q) (ha : ∃ x, q x ≠ 1) : q.ker ≤ L.proj.ker := by
  by_contra hn
  have hk := L.rigid q.ker (Simple.map_ker_eq_top _ L.surjective q hn)
  obtain ⟨x, hx⟩ := ha
  exact hx (show x ∈ q.ker from hk.symm ▸ Subgroup.mem_top x)

/-- The simple quotient descends to each nontrivial node image. -/
theorem quotient (q : L.J →* Q) (ha : ∃ x, q x ≠ 1) :
    ∃ f : q.range →* T, Function.Surjective f ∧
      (∀ x : L.J, f (q.rangeRestrict x) = L.proj x) ∧
      f.ker = L.proj.ker.map q.rangeRestrict := by
  obtain ⟨f, hf, e⟩ := Simple.descend_range q L.proj L.surjective (L.detects q ha)
  refine ⟨f, hf, e, ?_⟩
  apply Subgroup.ext
  intro z
  constructor
  · obtain ⟨x,rfl⟩ := q.rangeRestrict_surjective z
    intro hx
    exact ⟨x, MonoidHom.mem_ker.mpr ((e x).symm.trans (MonoidHom.mem_ker.mp hx)), rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact MonoidHom.mem_ker.mpr ((e x).trans (MonoidHom.mem_ker.mp hx))

variable {C : Subgroup G} (hC : L.J ≤ C) (q : C →* Q)

omit [Finite G] [IsSimpleGroup T] [Group.IsPerfect T] in
theorem local_onto (hC : L.J ≤ C) : Function.Surjective (p.comp C.subtype) := by
  intro t
  obtain ⟨x, rfl⟩ := L.surjective t
  exact ⟨Subgroup.inclusion hC x, rfl⟩

theorem local_kernel (ha : ∃ x, q (Subgroup.inclusion hC x) ≠ 1) :
    q.ker ≤ (p.comp C.subtype).ker := by
  have hk := L.detects (q.comp (Subgroup.inclusion hC)) ha
  intro x hx
  have hc : p x.val ∈ Subgroup.center T := by
    apply Subgroup.mem_center_iff.mpr
    intro t
    obtain ⟨z, rfl⟩ := L.surjective t
    change p z.val * p x.val = p x.val * p z.val
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    have hm : ⁅z.val, x.val⁆ ∈ L.J :=
      Subgroup.commutator_le_left L.J ⊤
        (Subgroup.commutator_mem_commutator z.property (Subgroup.mem_top _))
    have he : ⁅Subgroup.inclusion hC z, x⁆ ∈ q.ker :=
      Subgroup.commutator_le_right ⊤ q.ker
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hx)
    exact MonoidHom.mem_ker.mp (hk (show (⟨_,hm⟩ : L.J) ∈ (q.comp (Subgroup.inclusion hC)).ker
      from he))
  rw [Simple.center_bot, Subgroup.mem_bot] at hc
  exact hc

theorem local_order (ha : ∃ x, q (Subgroup.inclusion hC x) ≠ 1) :
    Nat.card ((p.ker.subgroupOf C).map q) * Nat.card T = Nat.card q.range :=
  observed_order (L.local_onto hC) (L.local_kernel hC q ha)

end Lift
end GI.Position
