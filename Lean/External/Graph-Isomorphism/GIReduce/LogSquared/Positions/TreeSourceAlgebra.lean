module

public import GIReduce.LogSquared.Positions.TreeSourceTests

@[expose] public section

/-!
# From equality of source rows to membership in every local operator algebra
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
namespace Batch
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (K : Subgroup S) (x y : V)

variable {R K x y}
    (E : R.Corrections ⊤ (R.orbitSpan K x)) (Y : Subgroup S) [Y.Normal]
    {I : Type} (W : RightAction (sourceGroup R K x) I)



variable (hc : R.Commutes K Y) (g : sourceGroup R K x)

include hc in
theorem everywhere (hs : g ∈ rowSet E Y W (outsideSource R K x) (outsideSource R K x))
    (hg : g.val ∈ Y) (i : I) : (E.lift g).val ∈ localAlgebra E Y W i := by
  let v := outsideSource R K x
  have hr := (rowTest_iff E Y W v v g (W.act i g⁻¹)).mp (hs _)
  rw [W.inv_act] at hr
  have hm : (E.lift g).val.unop v ∈ generated (localAlgebra E Y W i) v := by
    rw [← hr]
    refine ⟨v,(generated_iff _ _ _).mpr ⟨1,one_mem _,?_⟩,rfl⟩
    exact row_one v
  obtain ⟨a,ha,he⟩ := (generated_iff _ _ _).mp hm
  have heq : a = (E.lift g).val :=
    R.central_ext K _ v rfl (local_central E Y W hc i ha)
      (R.restricted_central K _ hc hg (E.carries g)) he
  exact heq ▸ ha

include hc in
theorem homogeneous_operators {s : S} (hs : s ∈ homogeneous E Y W) (hy : s ∈ Y) :
    ∃ g : sourceGroup R K x, g.val = s ∧
      ∀ i, (E.lift g).val ∈ localAlgebra E Y W i := by
  obtain ⟨g,hg,rfl⟩ := hs
  exact ⟨g,rfl,everywhere E Y W hc g hg hy⟩

end Batch

end Mixed
end GI.LogSquared.Positions
end

