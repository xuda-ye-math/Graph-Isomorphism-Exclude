module

public import GITheory.Abelian.Types.Moves
public import GITheory.Abelian.Types.RowsProduct

@[expose] public section

/-!
# Ambient transport of synchronized coordinate images
-/

namespace GI.Abelian.Types.Projection.Rows.Factors

variable {G Q I : Type*} [Group G] [Group Q] {H : Subgroup G}
    {p : Projection H Q} {S : p.Rows I}
    [H.Normal] {K : I → Type} [∀ i, Group (K i)] (D : S.Factors K)

theorem conjugate_insert (z : S.group) (f : I → H) :
    MulAut.conjNormal (D.denote z) (D.insert f) = D.insert (S.rotate z f) := by
  apply Subtype.ext
  rw [MulAut.conjNormal_apply]
  change D.denote z * D.denote (S.separately f) * (D.denote z)⁻¹ =
    D.denote (S.separately (S.rotate z f))
  rw [S.rotate_eq,map_mul,map_mul,map_inv]

theorem moves : Preliminary.Moves D.top D.product := by
  apply moves_of_kernel
  intro g i
  obtain ⟨z,rfl⟩ := D.denote_onto g
  refine ⟨S.action.act i (S.outer z),?_⟩
  intro x
  obtain ⟨f,rfl⟩ := D.insert_onto x
  rw [D.conjugate_insert,D.product_insert,D.product_insert]
  rw [← MonoidHom.mem_ker,← MonoidHom.mem_ker,D.move i (S.atRow z i),S.atRow_top,
    Rows.rotate,map_inv]
  rw [show ((MulAut.conjNormal (S.atRow z i))⁻¹ : MulAut H)
    (MulAut.conjNormal (S.atRow z i) (f (S.action.act i (S.outer z)))) = _ from
      (MulAut.conjNormal (S.atRow z i)).symm_apply_apply _]

end GI.Abelian.Types.Projection.Rows.Factors
