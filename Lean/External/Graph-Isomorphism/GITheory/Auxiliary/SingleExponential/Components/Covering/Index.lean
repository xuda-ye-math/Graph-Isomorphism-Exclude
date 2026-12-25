module

public import GITheory.Auxiliary.SingleExponential.Components.Covering.Prefix

@[expose] public section

/-!
# Two bounds on the matching subgroups

For an additional letter it suffices to record its images under the
permutation and one witness. For the overlap with the original subgroup
it suffices to record a single translate of the set.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Covering

variable {G X : Type*} [Group G] (π : G →* Equiv.Perm X) (K : Subgroup G) (A : Set X)

theorem count {Y : Type*} [Finite Y] (H L : Subgroup G) (f : L → Y)
    (h : ∀ g k, f g = f k → g.val⁻¹ * k.val ∈ H) :
    H.relIndex L ≤ Nat.card Y := by
  let D := H.subgroupOf L
  let e := fun q : L ⧸ D => f q.out
  refine Nat.card_le_card_of_injective e ?_
  intro q r he
  have t : (QuotientGroup.mk q.out : L ⧸ D) = QuotientGroup.mk r.out :=
    QuotientGroup.eq.mpr (h _ _ he)
  rwa [QuotientGroup.out_eq',QuotientGroup.out_eq'] at t

theorem mask_index [Fintype X] : (mask π A).relIndex K ≤ 2 ^ Fintype.card X := by
  let f := fun g : K => {x | π g.val⁻¹ x ∈ A}
  rw [← Fintype.card_set,← Nat.card_eq_fintype_card]
  apply count _ _ f
  intro g k e x
  have t : π k.val x ∈ f g ↔ π k.val x ∈ f k := by rw [e]
  change π g.val⁻¹ (π k.val x) ∈ A ↔ π k.val⁻¹ (π k.val x) ∈ A at t
  rw [← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,← map_mul,← map_mul,inv_mul_cancel,
    map_one,Equiv.Perm.one_apply] at t
  exact t

theorem overlap [Fintype X] :
    K.relIndex (gate π K A) * (gate π K A).index ≤ 2 ^ Fintype.card X * K.index := by
  rw [← Subgroup.index_inf,inf_gate,inf_comm,Subgroup.index_inf]
  exact Nat.mul_le_mul_right _ (mask_index π K A)

private theorem prepend (x : X) {g : G} (hg : g ∈ mask π A) (he : π g x = x) :
    g ∈ mask π (insert x A) := by
  intro y
  rw [Set.mem_insert_iff,Set.mem_insert_iff,hg y]
  exact or_congr ((congrArg (π g y = ·) he.symm).to_iff.trans (π g).injective.eq_iff) Iff.rfl

private theorem fixes {g h : G} {x : X} (e : π g x = π h x) : π (g⁻¹*h) x = x := by
  rw [map_mul,Equiv.Perm.mul_apply,← e,← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,
    map_one,Equiv.Perm.one_apply]

theorem increment [Fintype X] (x : X) :
    (gate π K (insert x A)).relIndex (gate π K A) ≤ Fintype.card X ^ 2 := by
  let w := fun g : gate π K A => Classical.choose g.property
  have hw (g : gate π K A) : w g ∈ K ⊓ mask π A ∧ agrees π A g.val (w g) :=
    Classical.choose_spec g.property
  let f := fun g : gate π K A => (π g.val x,π (w g) x)
  rw [sq,← Fintype.card_prod,← Nat.card_eq_fintype_card]
  apply count _ _ f
  intro g h e
  have a := fixes π (show π g.val x = π h.val x from congrArg Prod.fst e)
  have b := fixes π (show π (w g) x = π (w h) x from congrArg Prod.snd e)
  have kg := (hw g).1
  have kh := (hw h).1
  have k := (K ⊓ mask π A).mul_mem ((K ⊓ mask π A).inv_mem kg) kh
  refine ⟨_,⟨k.1,prepend π A x k.2 b⟩,?_⟩
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl | hy
  · exact a.trans b.symm
  · exact ((hw g).2.inv kg.2).mul (hw h).2 kh.2 y hy

theorem index_next [Fintype X] [Finite G] (x : X) :
    (gate π K (insert x A)).index ≤ Fintype.card X ^ 2 * (gate π K A).index := by
  let H := gate π K (insert x A)
  let L := gate π K A
  have h : H.index ≤ (H ⊓ L).index :=
    Nat.le_of_dvd Subgroup.index_pos (Subgroup.index_dvd_of_le inf_le_left)
  rw [Subgroup.index_inf] at h
  exact h.trans (Nat.mul_le_mul_right _ (increment π K A x))

end GI.Auxiliary.SingleExponential.Components.Covering
