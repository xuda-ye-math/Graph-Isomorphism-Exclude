module

public import GIReduce.Position.Batches.Selection.Bounded
public import GIReduce.Position.Batches.Selection.Alternating
public import GITheory.Group.Primitive.Order
public import GITheory.Group.Blocks.Kernel

@[expose] public section

/-!
# Choosing a flag from a primitive quotient

The order of the primitive image is computed by sifting. The proved
primitive order estimate justifies the alternating branch whenever the
image is too large to list. In particular this needs no classification
algorithm for primitive groups.
-/

namespace GI.Position.Batches.Selection

variable {G X P : Type*} [Group G] [Fintype X] [DecidableEq X]
  (σ : RightAction G X) (xs : List X) (hxs : ∀ x, x ∈ xs) (s : List G)
  (hs : listGroup s = ⊤)

def imageOrder :=
  let π := RightAction.ofPerm (MonoidHom.id (Equiv.Perm X))
  let gs := s.map σ.toPerm
  Sift.order (Sift.tentative π xs (Sift.strongList π xs gs))

include hxs hs in
theorem imageOrder_eq : imageOrder σ xs s = Nat.card σ.toPerm.range := by
  let π := RightAction.ofPerm (MonoidHom.id (Equiv.Perm X))
  have hi : Function.Injective π.toPerm := by
    rw [show π = _ from rfl,RightAction.toPerm_ofPerm]
    exact Function.injective_id
  have h := (Sift.strongList_correct π (Sift.isBase_of_faithful π hi xs hxs
    (listGroup (s.map σ.toPerm)))).2.2.order_eq
  rwa [listGroup_map,hs,Subgroup.map_top] at h

omit [Fintype X] [DecidableEq X] in
theorem range_nontrivial (ht : σ.Primitive) (x : X) : Nontrivial σ.toPerm.range := by
  have := ht.nontrivial
  obtain ⟨y,hy⟩ := exists_ne x
  obtain ⟨g,hg⟩ := ht.transitive x y
  apply (Subgroup.nontrivial_iff_exists_ne_one _).mpr
  refine ⟨σ.toPerm g,⟨g,rfl⟩,fun he => hy ?_⟩
  rw [← hg,← σ.inv_toPerm_apply,he,inv_one,Equiv.Perm.one_apply]

variable [Group.IsPerfect G]

theorem large_image (ht : σ.Primitive)
    (h : 2^(97 * Nat.card X) < Nat.card σ.toPerm.range) :
    7 ≤ Nat.card X ∧ σ.toPerm.range = alternatingGroup X := by
  constructor
  · by_contra! ha
    apply h.not_ge
    refine σ.toPerm.range.card_le_card_group.trans ?_
    rw [Nat.card_perm,pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
  · refine le_antisymm ?_ (by_contra fun hn => h.not_ge (σ.primitive_order ht hn))
    have he := congrArg (Subgroup.map σ.toPerm)
      (Group.IsPerfect.commutator_eq_top (G := G))
    rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top] at he
    exact he.ge.trans ((Subgroup.commutator_mono le_top le_top).trans
      alternatingGroup.commutator_perm_le)

variable [Finite G] [Fintype P] [DecidableEq P] (ρ : RightAction G P) (ps : List P)
  (hρ : Function.Injective ρ.toPerm) (hp : ∀ y, y ∈ ps)
  (x : X) {cap : ℕ} (hc : 2^(97 * Nat.card X) ≤ cap)

def primitive (ht : σ.Primitive) : Supplied G cap :=
  if he : imageOrder σ xs s ≤ cap then
    bounded s hs σ.toPerm (range_nontrivial σ ht x) ((imageOrder_eq σ xs hxs s hs).ge.trans he)
  else
    let h := large_image σ ht (lt_of_le_of_lt hc ((Nat.lt_of_not_ge he).trans_eq
      (imageOrder_eq σ xs hxs s hs)))
    alternating h.1 x ρ ps hρ hp s hs σ xs hxs h.2
      ((Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans hc))

def transitive [Nontrivial X] (ht : σ.Transitive) : Supplied G cap :=
  let η := Blocks.blockAction σ xs s hxs hs
  let ys := Blocks.blockPoints σ xs s hxs
  let h := Blocks.search_maximal σ xs s hxs hs
  primitive η ys (Blocks.blockPoints_cover σ xs s hxs) s hs ρ ps hρ hp (Quotient.mk _ x)
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h.card.2)).trans hc)
    (Blocks.search_primitive σ xs s hxs hs ht)

end GI.Position.Batches.Selection
