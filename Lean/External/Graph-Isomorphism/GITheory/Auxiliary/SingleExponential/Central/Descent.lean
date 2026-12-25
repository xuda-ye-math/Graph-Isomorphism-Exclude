module

public import GITheory.Auxiliary.SingleExponential.Central.Lower

@[expose] public section

/-!
# Descent along the repeated-copy arrow

Agreement on the repeated copies determines an allowed map on the larger
field even though the image of the arrow need not span that space.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Encoding

open Module

variable {F L G Ω W U S : Type} [Field F] [Field L] [Algebra F L] [Group G]
    [AddCommGroup U] [Module L U] [Module F U] [IsScalarTower F L U]
    [AddCommGroup S] [Module F S]

variable [AddCommGroup W] [Module L W] [Module F W] [IsScalarTower F L W]
    {ρ : RightAction G Ω} {ops : Ω → End L U} {ι : W →ₗ[L] U}
    {allow : G → End L W → Prop} {permit : G → End F S → Prop}

structure Descent (δ : S →ₗ[F] W) (allow : G → End L W → Prop)
    (permit : G → End F S → Prop) : Prop where
  criterion : ∀ g A, permit g A ↔ ∃ B, allow g B ∧ Over δ A (B.restrictScalars F)
  unique : ∀ {g A B C}, allow g B → allow g C →
    Over δ A (B.restrictScalars F) → Over δ A (C.restrictScalars F) → B = C

variable {δ : S →ₗ[F] W}
    (h : Exact ρ ops ι allow) (d : Descent δ allow permit)
    (a : L) (ha : Algebra.adjoin F ({a} : Set L) = ⊤)

abbrev arrow (ι : W →ₗ[L] U) (δ : S →ₗ[F] W) := (ι.restrictScalars F).comp δ

include h in
theorem descend_over {A : End F S} {B : End L W} {C : End L U} (he : Over ι B C) :
    Over (arrow ι δ) A (C.restrictScalars F) ↔ Over δ A (B.restrictScalars F) := by
  change (∀ s, C (ι (δ s)) = ι (δ (A s))) ↔ ∀ s, B (δ s) = δ (A s)
  apply forall_congr'
  intro s
  rw [he,h.injective.eq_iff]

include h d ha

theorem descend :
    Exact (extra 4 ρ) (lower ops a (arrow ι δ)) (LinearMap.inl F S U) permit := by
  refine ⟨LinearMap.inl_injective,?_,?_,?_⟩
  · intro g V hv
    obtain ⟨A,C,rfl,hc,he⟩ := factor _ _ _ _ ha hv
    obtain ⟨B,hb,ht⟩ := h.restrict hc
    refine ⟨A,(d.criterion g A).mpr ⟨B,hb,(descend_over h ht).mp he⟩,?_⟩
    exact fun s => Prod.ext rfl (map_zero C)
  · intro g A hp
    obtain ⟨B,hb,he⟩ := (d.criterion g A).mp hp
    obtain ⟨C,hc,ht⟩ := h.extend hb
    exact ⟨_,satisfy _ _ _ _ g A C hc ((descend_over h ht).mpr he),
      fun s => Prod.ext rfl (map_zero C)⟩
  intro g A V V' hv hv' he he'
  obtain ⟨B,C,rfl,hc,hb⟩ := factor _ _ _ _ ha hv
  obtain ⟨B',C',rfl,hc',hb'⟩ := factor _ _ _ _ ha hv'
  have e : B = A := LinearMap.ext fun s => congrArg Prod.fst (he s)
  have e' : B' = A := LinearMap.ext fun s => congrArg Prod.fst (he' s)
  subst B B'
  obtain ⟨D,hd,ht⟩ := h.restrict hc
  obtain ⟨D',hd',ht'⟩ := h.restrict hc'
  have ed := d.unique hd hd' ((descend_over h ht).mp hb) ((descend_over h ht').mp hb')
  subst D'
  rw [h.unique hc hc' ht ht']

end GI.Auxiliary.SingleExponential.Central.Encoding
