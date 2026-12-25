module

public import GIReduce.LogSquared.Positions.TreeCutGradeRun

@[expose] public section

/-!
# Identify the last quotient with the original cyclic comparison
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {p : ℕ} [Fact p.Prime] {G K : Type} [Group G] [Group K]
variable {C F V : Type} [Ring C] [Field F] [Algebra F C]
    [AddCommGroup V] [Module F V] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (A : Context F G V C) (x y : V)

def cyclicCover : Blocks.Sections.Cover Cᵐᵒᵖ F G V where
  act := A.action.act
  twist _ := RingEquiv.refl _
  compatible g a v := A.commutes g v a.unop
  unit g h := by
    obtain ⟨c,hc⟩ := A.action.act_mul g h
    refine ⟨Units.map (algebraMap F Cᵐᵒᵖ).toMonoidHom c,fun v => ?_⟩
    change A.action.act (g*h) v =
      (algebraMap F Cᵐᵒᵖ c.val) • A.action.act h (A.action.act g v)
    rw [Algebra.algebraMap_eq_smul_one,smul_assoc,one_smul,hc]

theorem cyclic_labels [Module.Finite F C] :
    {g | (cyclicCover A).move (Submodule.span Cᵐᵒᵖ {x}) g = Submodule.span Cᵐᵒᵖ {y}} =
    mixedSet A.action C x y := by
  ext g
  rw [Set.mem_ofPred_eq,Blocks.Sections.Cover.move_span,cyclic_eq_iff_unit F]
  rfl

end Cut

end Mixed
end GI.LogSquared.Positions
end

