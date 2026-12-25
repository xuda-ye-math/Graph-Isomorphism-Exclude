module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Mask
public import GIReduce.Abelian.Types.CopiedLayout

@[expose] public section

/-!
# The rows in a copied presentation are independent

Injectivity of the complete presentation on row functions is not
needed. The top of a separate insertion is trivial. On a copied site
the only coordinate inspected by the action is the site's own row.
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

theorem separate_fixed (f : Index ρ H → H) (y : Fin (m + (r.carriers labels).length))
    (h : ∀ i, r.labelOf (m := m) labels hn hf y = some i → f i = 1) :
    r.presentation labels hn hf p hs u (p.separately ρ f) y = y := by
  let e := r.blocks (m := m) labels hn hf
  obtain ⟨a,rfl⟩ := e.surjective y
  let z := p.separately ρ f
  suffices he : (D.parallel p hs u).act a z = a by
    have hfix : (D.parallel p hs u).act a z⁻¹ = a := by
      simpa only [he] using (D.parallel p hs u).act_inv a z
    change e.permCongr ((D.parallel p hs u).toPerm z) (e a) = e a
    rw [Equiv.permCongr_apply,e.symm_apply_apply,RightAction.toPerm_apply,hfix]
  have hz : p.outer ρ z = 1 := rfl
  cases a with
  | inl x =>
    rw [parallel,RightAction.sum_inl,RightAction.ofPerm_act,MonoidHom.comp_apply,hz,
      map_one,inv_one,Equiv.Perm.one_apply]
  | inr a =>
    obtain ⟨i,x⟩ := a
    have hi : f i = 1 := h i (Ownership.owner_right e i x)
    have hr : p.row ρ z i = 1 := congrArg Subtype.val hi
    erw [parallel,RightAction.sum_inr]
    apply congrArg Sum.inr
    apply D.forget_injective
    exact Prod.ext (by
      change (p.labels ρ).act i (p.outer ρ z) = i
      rw [hz,RightAction.act_one]) (by
      change D.points.act x.val (p.row ρ z i) = x.val
      rw [hr,RightAction.act_one])

theorem layout_masked (C : Cover.Chart (r.presentation labels hn hf p hs u).range Q
      (Index ρ H) (m + (r.carriers labels).length))
    (hπ : C.view.ρ.toPerm = (r.presentation labels hn hf p hs u).range.subtype)
    (hθ : ∀ z, C.top ((r.presentation labels hn hf p hs u).rangeRestrict z) = p.outer ρ z)
    (s : List H) (gen : listGroup s = ⊤)
    (hclip : C.clip = Masking.restrict (p.separately ρ)
      (r.presentation labels hn hf p hs u) labels s) :
    (r.layout labels hn hf p hs u C hπ hθ).Masked := by
  apply Masking.masked (p.separately ρ) _ labels s C _ hf gen hπ hclip
  · intro z hz
    exact (p.separately_range ρ).ge ((hθ z).symm.trans hz)
  · exact r.separate_fixed labels hn hf p hs u

end GI.Abelian.Types.Layer.LocalPoints.Scan
