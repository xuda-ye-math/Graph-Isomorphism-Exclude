module

public import GITheory.Position.Build.Children
public import GITheory.Position.Price.Residual

@[expose] public section

/-!
# Isolating the primitive-order input for a transitive region

The factorial bound suffices up to 2^100 children. The remaining premise
only concerns larger primitive images missing the alternating group.
It is a proposition and has no global instance.
-/

noncomputable section
namespace GI.Position
universe u v

def PrimitiveOrder (m : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (Y : Type v) [Fintype Y] [DecidableEq Y]
    (ρ : RightAction G Y), ρ.Primitive → 2^100 < Nat.card Y → Nat.card Y ≤ m →
    ¬ alternatingGroup Y ≤ ρ.toPerm.range →
      Nat.card ρ.toPerm.range ≤ 2^(100*Nat.card Y)

theorem primitive_small {m : ℕ} (h : m ≤ 2^100) : PrimitiveOrder.{u,v} m := by
  intro G _ _ Y _ _ ρ _ ht hm
  exact False.elim (ht.not_ge (hm.trans h))

namespace LocalAction.Partition

variable {S : Type u} {X : Type v} [Group S] {D : Slots S X} {R : LocalAction.{u,v,v} D}
  {P : R.Piece} (A : Partition P)

theorem order_eq : A.obs.size ⊤ = Nat.card A.children.toPerm.range :=
  congrArg (fun K : Subgroup (Equiv.Perm A.Y) => Nat.card K)
    (show A.obs.image ⊤ = A.children.toPerm.range by
      change ((⊤ : Subgroup S).subgroupOf (R.stab P.val)).map A.children.toPerm = _
      rw [Subgroup.subgroupOf, Subgroup.comap_top, Subgroup.map_top])

theorem factorial : A.obs.size ⊤ ≤ (Nat.card A.Y).factorial := by
  rw [A.order_eq, ← Nat.card_perm]
  exact Subgroup.card_le_card_group _

def special [Fintype A.Y] [DecidableEq A.Y]
    (h7 : 7 ≤ Nat.card A.Y) (ha : alternatingGroup A.Y ≤ A.children.toPerm.range)
    (hd : A.d < Nat.card A.Y - 1)
    (hl : ∀ x ∈ P.val, Nat.card (R.atSlot x).Q < altSize (Nat.card A.Y-1)) :
    Special R A.obs P.val where
  Y := A.Y
  letters := inferInstance
  dec := inferInstance
  degree := h7
  action := A.children.toPerm
  full := ha
  faithful := le_rfl
  child := A.block
  d := A.d
  size := A.size
  small := hd
  covers := A.covers
  stable := A.stable
  order y x hx := hl x ((A.block_lt y).1 hx)

theorem choose_weight [Finite S] [Fintype X] (hprim : PrimitiveOrder.{u,v} (Fintype.card X))
    (t : ℕ) (hl : ∀ x, Nat.card (R.atSlot x).Q ≤ 2^t) :
    ∃ w : ℕ, (P.val.card ≤ w ∨ ∃ N : Special R A.obs P.val, 5*N.d ≤ w) ∧
      Price.Cases t (Nat.card A.Y) A.d (A.obs.size ⊤) w := by
  classical
  let := Fintype.ofFinite A.Y
  by_cases hs : Nat.card A.Y ≤ 2^100
  · exact ⟨P.val.card,Or.inl le_rfl,Or.inl (Price.factorial_power A.factorial hs)⟩
  have h7 : 7 ≤ Nat.card A.Y := (show 7 ≤ 2^100 by decide).trans (lt_of_not_ge hs).le
  by_cases ha : alternatingGroup A.Y ≤ A.children.toPerm.range
  · by_cases hd : A.d < Nat.card A.Y - 1
    · by_cases he : altSize (Nat.card A.Y - 1) ≤ 2^t
      · exact ⟨P.val.card,Or.inl le_rfl,Or.inr (Or.inr (Or.inr
          ⟨h7,by omega,he,A.card.le⟩))⟩
      · let N := A.special h7 ha hd (fun x _ => (hl x).trans_lt (lt_of_not_ge he))
        exact ⟨5*A.d,Or.inr ⟨N,le_rfl⟩,Or.inr (Or.inl le_rfl)⟩
    · exact ⟨P.val.card,Or.inl le_rfl,Or.inr (Or.inr (Or.inl (by omega)))⟩
  · have hmax : Nat.card A.Y ≤ Fintype.card X := by
      have h := A.maximal.card.2
      rw [Nat.card_eq_fintype_card (α := P.val), Fintype.card_coe] at h
      exact h.trans (Finset.card_le_univ _)
    refine ⟨P.val.card,Or.inl le_rfl,Or.inl ?_⟩
    rw [A.order_eq]
    exact hprim _ _ _ A.primitive (lt_of_not_ge hs) hmax ha

end LocalAction.Partition
end GI.Position
