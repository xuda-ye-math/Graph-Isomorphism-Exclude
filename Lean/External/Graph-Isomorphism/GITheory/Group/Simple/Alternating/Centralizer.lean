module

public import GITheory.Group.Simple.Subnormal
public import GITheory.Group.Simple.Alternating.Counts

@[expose] public section

/-!
# Centralizers of elements of order three in the alternating group

The full symmetric centralizer contains an odd element, since
otherwise at most one letter would be fixed and the cycle lengths
would be distinct. Its alternating part therefore has index two.
-/

namespace GI.Alternating

open Equiv Subgroup

theorem centralizer_card_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (g : G) :
    Nat.card (centralizer {g}) = Nat.card (centralizer {e g}) := by
  have he : (centralizer {g}).map e.toMonoidHom = centralizer {e g} := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [mem_map_equiv, e.symm_apply_apply, mem_centralizer_singleton_iff,
      mem_centralizer_singleton_iff, commute_iff_eq, commute_iff_eq, ← map_mul, ← map_mul, e.injective.eq_iff]
  rw [← he]
  exact Nat.card_congr (e.subgroupMap _).toEquiv

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Swap the two subgroup membership certificates. -/
def evenCentralizer (g : alternatingGroup X) :
    centralizer {g} ≃ (alternatingGroup X).subgroupOf (centralizer {g.val}) where
  toFun a := ⟨⟨a.val.val, mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (mem_centralizer_singleton_iff.mp a.property))⟩, a.val.property⟩
  invFun b := ⟨⟨b.val.val, b.property⟩, mem_centralizer_singleton_iff.mpr
    (Subtype.ext (mem_centralizer_singleton_iff.mp b.val.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem odd_member (hx : 7 ≤ Nat.card X) (g : Perm X) {k : ℕ}
    (hg : g.cycleType = Multiset.replicate k 3) :
    ¬ centralizer {g} ≤ alternatingGroup X := by
  intro h
  have h1 := Perm.count_le_one_of_centralizer_le_alternating h 3
  have h2 := Perm.card_le_of_centralizer_le_alternating h
  rw [hg, Multiset.count_replicate_self] at h1
  rw [hg, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at h2
  rw [Nat.card_eq_fintype_card] at hx
  omega

theorem alternating_centralizer_card (hx : 7 ≤ Nat.card X) (g : alternatingGroup X)
    {k : ℕ} (hk : 0 < k) (hg : g.val.cycleType = Multiset.replicate k 3) :
    2 * Nat.card (centralizer {g}) = centralSize (Nat.card X) k := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let C := centralizer {g.val}
  let A := alternatingGroup X
  have htop : A.relIndex ⊤ = 2 := relIndex_top_right A |>.trans alternatingGroup.index_eq_two
  have h2 : A.relIndex C ≤ 2 := (relIndex_le_of_le_right (K := C) le_top
    (show A.relIndex ⊤ ≠ 0 by omega)).trans htop.le
  have h0 : A.relIndex C ≠ 0 := index_ne_zero_of_finite
  have h1 : A.relIndex C ≠ 1 := fun h =>
    odd_member hx _ hg (subgroupOf_eq_top.mp (index_eq_one.mp h))
  have hi : (A.subgroupOf C).index = 2 := show A.relIndex C = 2 by omega
  rw [Nat.card_congr (evenCentralizer g), ← hi, index_mul_card]
  unfold C
  rw [Perm.nat_card_centralizer, hg, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id,
    Multiset.prod_replicate, Multiset.toFinset_replicate, ite_eq_right hk.ne', Finset.prod_singleton,
    Multiset.count_replicate_self, Nat.card_eq_fintype_card]
  rfl

theorem three_cycle_card (hx : 7 ≤ Nat.card X) (g : alternatingGroup X)
    (hg : g.val.IsThreeCycle) :
    2 * Nat.card (centralizer {g}) = centralSize (Nat.card X) 1 :=
  alternating_centralizer_card hx g (by decide) (by simpa [Perm.IsThreeCycle] using hg)

end GI.Alternating
