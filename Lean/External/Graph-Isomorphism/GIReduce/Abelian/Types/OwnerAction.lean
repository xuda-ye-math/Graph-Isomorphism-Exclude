module

public import GIReduce.Abelian.Types.Ownership

@[expose] public section

/-!
# Ownership and fixed points under the copied permutation action
-/

namespace GI.Abelian.Types.Layer.LocalPoints.Scan

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable
open GI.Abelian.Preliminary

variable {F G V M I X : Type} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup M] [Module F M]
    {ρ : LinearRight F G V} {σ : LinearRight F G M} {H : Subgroup G}
    {L : Layer σ ρ H I} {D : L.LocalPoints X} [Finite V]
    {Q : Type} [Group Q] [H.Normal] (r : D.Scan)
    [DecidableEq X] [DecidableEq (Index ρ H)] (labels : List (Index ρ H))
    (hn : labels.Nodup) (hf : ∀ i, i ∈ labels) (p : Projection H Q) (hs : Semisimple ρ H)
    {m : ℕ} (u : Q →* Equiv.Perm (Fin m))

def labelOf :=
  Ownership.owner (D := D.Site) (r.blocks (m := m) labels hn hf)

theorem label_action (z : p.synchronized ρ)
    (y : Fin (m + (r.carriers labels).length)) :
    r.labelOf labels hn hf (m := m) (r.presentation labels hn hf p hs u z y) =
      withEmpty ((p.labels ρ).toPerm (p.outer ρ z)) (r.labelOf labels hn hf (m := m) y) := by
  let e := r.blocks (m := m) labels hn hf
  obtain ⟨a,rfl⟩ := e.surjective y
  change Ownership.owner e (e.permCongr ((D.parallel p hs u).toPerm z) (e a)) = _
  rw [Equiv.permCongr_apply,e.symm_apply_apply,RightAction.toPerm_apply]
  change Ownership.owner e _ = withEmpty _ (Ownership.owner e (e a))
  cases a with
  | inl a => erw [parallel,RightAction.sum_inl,Ownership.owner_left,Ownership.owner_left,
      withEmpty_none]
  | inr a =>
    obtain ⟨i,x⟩ := a
    erw [parallel,RightAction.sum_inr,Ownership.owner_right,Ownership.owner_right,
      withEmpty_some,RightAction.toPerm_apply,map_inv]

theorem fixed_row [Finite I] [Fintype (Index ρ H)] (z : p.synchronized ρ) (hz : p.outer ρ z = 1)
    (i : Index ρ H)
    (fix : ∀ y, r.labelOf (m := m) labels hn hf y = some i →
      r.presentation labels hn hf p hs u z y = y) :
    ∀ v ∈ part i, (p.linear ρ).act (p.denote ρ z) v = v := by
  have ht : ∀ x : D.Site i, (D.copied p hs).act ⟨i,x⟩ z = ⟨i,x⟩ := by
    intro x
    let e := r.blocks (m := m) labels hn hf
    let y := e (.inr ⟨i,x⟩)
    have he := fix y (Ownership.owner_right e i x)
    have hv : (r.presentation labels hn hf p hs u z)⁻¹ y = y := by
      exact (r.presentation labels hn hf p hs u z).symm_apply_eq.mpr he.symm
    rw [← map_inv] at hv
    change e.permCongr ((D.parallel p hs u).toPerm z⁻¹) (e (.inr ⟨i,x⟩)) = e (.inr ⟨i,x⟩) at hv
    erw [Equiv.permCongr_apply,e.symm_apply_apply,RightAction.toPerm_apply,inv_inv,
      parallel,RightAction.sum_inr] at hv
    exact Sum.inr.inj (e.injective hv)
  intro v hv
  exact (p.denote_act ρ z i hv).trans (D.pointwise_condition p hs z hz i ht v hv)

end GI.Abelian.Types.Layer.LocalPoints.Scan
