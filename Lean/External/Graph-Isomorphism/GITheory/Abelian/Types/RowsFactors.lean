module

public import GITheory.Abelian.Types.RowsMatch

@[expose] public section

/-!
# Factor images of arbitrary synchronized rows

The input specifies the actual coordinate groups of the old kernel,
including their transport law. A kernel lift invisible on a given
coordinate preserves the success condition on that row.
-/

namespace GI.Abelian.Types.Projection.Rows

variable {G Q I : Type*} [Group G] [Group Q] {H : Subgroup G}
    {p : Projection H Q} (S : p.Rows I)

variable [H.Normal]

structure Factors (S : p.Rows I) (K : I → Type*) [∀ i, Group (K i)] where
  project : ∀ i, H →* K i
  onto : ∀ i, Function.Surjective (project i)
  silent : ∀ i (h : H) (g : G), h ∈ (project i).ker →
    (h.val * g ∈ S.table i (S.action.act i (p.π g)) ↔
      g ∈ S.table i (S.action.act i (p.π g)))
  move : ∀ i (g : G) (h : H), h ∈ (project i).ker ↔
    MulAut.conjNormal g⁻¹ h ∈ (project (S.action.act i (p.π g))).ker

omit [H.Normal] in
theorem separately_injective : Function.Injective S.separately := by
  intro f k he
  exact funext fun i => Subtype.ext (congrArg (fun z => S.atRow z i) he)

omit [H.Normal] in
theorem separately_outer (f : I → H) : S.outer (S.separately f) = 1 := rfl

omit [H.Normal] in
theorem separately_at (f : I → H) (i : I) : S.atRow (S.separately f) i = (f i).val := rfl

def rotate (z : S.group) (f : I → H) (i : I) : H :=
  MulAut.conjNormal (S.atRow z i) (f (S.action.act i (S.outer z)))

theorem rotate_eq (z : S.group) (f : I → H) :
    S.separately (S.rotate z f) = z * S.separately f * z⁻¹ := by
  apply S.group_ext
  · rw [S.separately_outer,map_mul,map_mul,S.separately_outer,map_inv,mul_one,mul_inv_cancel]
  · intro i
    rw [S.separately_at,S.atRow_mul,S.atRow_mul,map_mul,S.separately_outer,
      mul_one,S.atRow_inv,RightAction.act_inv,S.separately_at,rotate,MulAut.conjNormal_apply]

end GI.Abelian.Types.Projection.Rows
