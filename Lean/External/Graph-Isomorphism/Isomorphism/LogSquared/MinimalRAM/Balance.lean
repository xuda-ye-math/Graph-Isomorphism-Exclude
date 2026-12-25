module

public import GITheory.Group.Services.Mass

@[expose] public section

/-! # Checking an intersection by comparing orders -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open scoped _root_.Classical



open Subgroup GI.ChiefStep

variable {G : Type} [Group G] {A B U : Subgroup G} [B.Normal] [U.Normal]

theorem covered (h : ChiefStep B U) (eq : A ⊔ B = U) :
    Nat.card (A ⊓ B : Subgroup G) * Nat.card U = Nat.card A * Nat.card B := by
  have le : A ≤ U := le_sup_left.trans eq.le
  have e : sectionGroup B A = sectionGroup B U := by
    unfold sectionGroup
    have hz : B.map (QuotientGroup.mk' B) = ⊥ :=
      (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' B).ge
    rw [← eq,Subgroup.map_sup,hz,sup_bot_eq]
  have s := h.card_layer A
  have t := h.card_layer U
  rw [inf_eq_left.mpr le,e] at s
  rw [inf_eq_right.mpr h.strict.le,inf_idem] at t
  calc
    _ = Nat.card (A ⊓ B : Subgroup G) *
        (Nat.card B * Nat.card (sectionGroup B U)) := congrArg _ t.symm
    _ = _ := by rw [mul_comm (Nat.card B),← mul_assoc,s]

theorem check [Finite G] (h : ChiefStep B U) (eq : A ⊔ B = U) {D : Subgroup G}
    (ha : D ≤ A) (hb : D ≤ B) :
    A ⊓ B ≤ D ↔ Nat.card A * Nat.card B = Nat.card D * Nat.card U := by
  rw [← covered h eq]
  have le : D ≤ A ⊓ B := le_inf ha hb
  exact ⟨fun u => by rw [le_antisymm u le],fun e =>
    (Subgroup.eq_of_le_of_card_ge le (Nat.eq_of_mul_eq_mul_right Nat.card_pos e).le).ge⟩

theorem isolated (h : ChiefStep B U) (eq : A ⊔ B = U) {D : Subgroup G}
    [A.Normal] [D.Normal] (ha : D ≤ A) (cut : A ⊓ B ≤ D) (hb : D ≤ B) :
    ChiefStep D A := by
  refine ⟨lt_of_le_not_ge ha ?_,?_⟩
  · intro tle
    exact h.strict.not_ge (eq.ge.trans (sup_le (tle.trans hb) le_rfl))
  intro N hn ld nd
  rcases h.gap (N ⊔ B) inferInstance le_sup_right ((sup_le_sup_right nd B).trans eq.le)
    with low | high
  · exact Or.inl (le_antisymm ((le_inf nd (le_sup_left.trans low.le)).trans cut) ld)
  right
  apply le_antisymm nd
  intro x hx
  have l : x ∈ N ⊔ B := ((le_sup_left.trans eq.le).trans high.ge : A ≤ N ⊔ B) hx
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup_of_normal_right.mp l
  exact N.mul_mem hu (ld (cut ⟨(A.mul_mem_cancel_left (nd hu)).mp hx,hv⟩))

end GI.LogSquared.MinimalRAM
end
