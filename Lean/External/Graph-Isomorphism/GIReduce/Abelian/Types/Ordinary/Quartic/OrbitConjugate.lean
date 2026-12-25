module

public import GIReduce.Abelian.Types.Ordinary.Quartic.WreathLayout
public import GITheory.Abelian.Types.RowsMoves

@[expose] public section

/-!
# Covariance on synchronized orbit charts

The exterior action transports the kernels of the row projections.
This gives covariance for clipping in every chart carrying this action.
-/

namespace GI.Abelian.Types.Projection.Rows.Factors

open GI.Abelian.Preliminary

variable {G Q I : Type*} [Group G] [Group Q] {H : Subgroup G}
    {p : Projection H Q} {S : p.Rows I}
    [H.Normal] {K : I → Type} [∀ i, Group (K i)] (D : S.Factors K)

theorem conjugate_entry (g : D.Ambient) (i : I) (x : D.top.ker) :
    D.product (MulAut.conjNormal g x) i = 1 ↔
      D.product x ((S.action.toPerm (D.top g)).symm i) = 1 := by
  change _ ↔ D.product x ((S.action.toPerm (D.top g))⁻¹ i) = 1
  rw [RightAction.inv_toPerm_apply]
  obtain ⟨z,rfl⟩ := D.denote_onto g
  obtain ⟨f,rfl⟩ := D.insert_onto x
  rw [D.conjugate_insert,D.product_insert,D.product_insert]
  rw [← MonoidHom.mem_ker,← MonoidHom.mem_ker,D.move i (S.atRow z i),S.atRow_top,
    Rows.rotate,map_inv]
  rw [show ((MulAut.conjNormal (S.atRow z i))⁻¹ : MulAut H)
    (MulAut.conjNormal (S.atRow z i) (f (S.action.act i (S.outer z)))) = _ from
      (MulAut.conjNormal (S.atRow z i)).symm_apply_apply _]
  rfl

variable [DecidableEq I] {A : Type} [Group A] {n : ℕ} {C : Cover.Chart A Q I n}
  {q : A →* D.Ambient} (h : C.Valid q D.top D.product)

include h in
theorem clip_conjugate (g : A) (x : C.top.ker) (i j : I)
    (he : withEmpty (S.action.toPerm (C.top g)) (some i) = some j) :
    q (C.clip (Direct.singleton j) (MulAut.conjNormal g x).val) =
      q g * q (C.clip (Direct.singleton i) x.val) * (q g)⁻¹ := by
  have hj : S.action.toPerm (D.top (q g)) i = j := by
    change S.action.toPerm ((D.top.comp q) g) i = j
    rw [← h.top]
    exact Option.some.inj he
  let f := Direct.toKernel q D.top C.top h.top
  have hm : f (MulAut.conjNormal g x) = MulAut.conjNormal (q g) (f x) := by
    apply Subtype.ext
    change q (g * x.val * g⁻¹) = q g * q x.val * (q g)⁻¹
    rw [map_mul,map_mul,map_inv]
  rw [Direct.clip_eq _ _ _ _ h.top _ h.clip Direct.singleton j,
    Direct.clip_eq _ _ _ _ h.top _ h.clip Direct.singleton i,← hj]
  change (Direct.mask _ _ _ _ (f _)).val = _
  rw [hm,mask_conjugate _ _ _ _ (D.conjugate_entry (q g))]
  rfl

end GI.Abelian.Types.Projection.Rows.Factors
