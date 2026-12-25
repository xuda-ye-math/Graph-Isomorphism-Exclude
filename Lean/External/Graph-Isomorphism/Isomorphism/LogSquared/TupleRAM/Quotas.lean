module

public import Isomorphism.LogSquared.TupleRAM.Outcome

@[expose] public section

/-! # Testing both index cutoffs by counting qualifying rows of the cover -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open CosetPlay Star.Residual
variable {T G X : Type} [Group T] [DecidableEq T] [Group G] [DecidableEq X]
    {B E n m : ℕ} (D : Star.Listing T) (A : Star.Listing G) (φ : G →* T)
    (ho : Function.Surjective φ) (τ : RightAction G (Fin n)) (i : Fin n) (σ : RightAction G X)

theorem quotas [Finite G] (l : List X) :
    test A τ i σ B E l = true ↔
    Nat.card (Star.fixed σ l).group ≤ B * Nat.card (last τ i σ l).group ∧
    Nat.card G ≤ E * Nat.card (last τ i σ l).group := by
  rw [Star.Residual.test_iff]
  constructor
  · intro h
    have he := Subgroup.relIndex_mul_card (last τ i σ l).group (Star.fixed σ l).group
    rw [inf_eq_left.mpr (inside τ i σ l)] at he
    exact ⟨he.ge.trans (Nat.mul_le_mul_right _ h.step),
      (last τ i σ l).group.index_mul_card.ge.trans (Nat.mul_le_mul_right _ h.leaves)⟩
  exact fun h => good_of_count τ i σ l _ le_rfl h.1 h.2

theorem cardinal {Y : Type} [Finite Y] (w : CoverTable Y) (S : Set Y) [DecidablePred (· ∈ S)] :
    (w.rows.filter fun y => decide (y ∈ S)).length = Nat.card S := by
  let l := w.rows.filter fun y => decide (y ∈ S)
  let e : S ≃ {y // y ∈ l} :=
    Equiv.subtypeEquivRight fun y => by simp [l,w.all y]
  have h : l.Nodup := w.unique.filter _
  let u : CoverTable S := ⟨l.attach.map e.symm,fun x => List.mem_map.mpr
    ⟨e x,List.mem_attach _ _,e.symm_apply_apply x⟩,h.attach.map e.symm.injective⟩
  exact (show (l.attach.map e.symm).length = l.length by simp).symm.trans u.length

end GI.LogSquared.Wide.Wire.TuplePlay
end
