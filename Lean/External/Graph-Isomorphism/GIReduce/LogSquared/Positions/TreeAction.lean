module

public import GIReduce.LogSquared.Positions.TreePull

@[expose] public section

/-!
# A genuine action on indexed submodules, independent of the selected correction
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
namespace Batch
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    {R : Context F S V C} {U : Submodule F V}
    (E : R.Corrections ⊤ U) (Y : Subgroup S)
    {I : Type} (W : RightAction (R.batchGroup ⊤ U) I)

def RowPoint :=
  {z : I × Submodule F U // Stable (localAlgebra E Y W z.1) z.2}

variable [Y.Normal]

theorem defect_map (P : Submodule F U) {i : I} (g : R.batchGroup ⊤ U)
    (hp : Stable (localAlgebra E Y W i) P) (u : (induced C U)ˣ) :
    P.map ((E.lift g).val * u.val.val).unop = P.map (E.lift g).val.unop := by
  have hh := map_stable E Y W i g hp
  let v := Units.map (induced C U).val.toMonoidHom u
  change P.map (v.val.unop.comp (E.lift g).val.unop) = _
  rw [Submodule.map_comp]
  exact stable_unit _ hh v (E.induced_le _ u.val.property)
    (E.induced_le _ (↑u⁻¹ : induced C U).property)

def rowAction : RightAction (R.batchGroup ⊤ U) (RowPoint E Y W) where
  act z g := ⟨(W.act z.val.1 g,z.val.2.map (E.lift g).val.unop),
    map_stable E Y W z.val.1 g z.property⟩
  act_one z := by
    apply Subtype.ext
    exact Prod.ext (W.act_one _) (by
      change z.val.2.map (E.lift 1).val.unop = z.val.2
      rw [E.lift_one]
      exact Submodule.map_id _)
  act_mul z g h := by
    apply Subtype.ext
    refine Prod.ext (W.act_mul _ _ _) ?_
    change z.val.2.map (E.lift (g*h)).val.unop =
      (z.val.2.map (E.lift g).val.unop).map (E.lift h).val.unop
    obtain ⟨u,hu⟩ := E.lift_mul g h
    rw [← Submodule.map_comp]
    change _ = z.val.2.map ((E.lift g).val * (E.lift h).val).unop
    rw [hu,defect_map E Y W z.val.2 (i := z.val.1) (g*h) z.property]

theorem independent (z : RowPoint E Y W) (g : R.batchGroup ⊤ U)
    {c : Cˣ} (hc : U.map (R.move g.val c).toLinearMap = U) :
    z.val.2.map (restrictTo hc).val.unop = ((rowAction E Y W).act z g).val.2 := by
  obtain ⟨u,hu⟩ := R.restrict_diff_unit (E.carries g) hc
  rw [hu]
  exact defect_map E Y W z.val.2 (i := z.val.1) g z.property u

end Batch

end Mixed
end GI.LogSquared.Positions
end

