module

public import GITheory.LogSquared.Classical.SpBlock
public import GITheory.LogSquared.Classical.CatalogCover

@[expose] public section

/-!
# Odd central parameters in the catalogue symplectic group
-/

namespace GI.LogSquared.Classical.Twist.Data.Symplectic
open CFSG.Open Matrix
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] {n : ℕ}

theorem shear_exists (z : Col n F) (t : F) :
    ∃ g : StatedSp (n+1) F, ∀ x, motion g x = (form n F).shear z t x := by
  obtain ⟨e,he,h⟩ := (form n F).shear_equiv bracket_linear z t
  exact ⟨fromPlane e h,fun x => (planeAct_fromPlane e h x).trans (he x)⟩

def row (z : Col n F) (t : F) : StatedSp (n+1) F := (shear_exists z t).choose

theorem rows : Alternating.PlaneAction (form n F) embed shift motion row :=
  ⟨bracket_linear,motion_injective,fun z t => (shear_exists z t).choose_spec,
   planeAct_embed,fun g t v => map_smul (act g) t v,invariant⟩

def parameters : Parameters (embed (n := n) (F := F)) (Col n F) F := rows.parameters

theorem test_image (h : (2 : F) ≠ 0) :
    QuotientGroup.mk' ((StatedScalars _ F).subgroupOf (StatedSp (n+1) F))
      (parameters.center (parameters (n := n)).test) ≠ 1 := by
  apply nonscalar_image
  rintro ⟨a,ha⟩
  apply (rows (n := n)).nonscalar h
  refine ⟨a,fun x => ?_⟩
  change coords ((parameters (F := F) (n := n)).center (parameters (F := F) (n := n)).test • coords.symm x) = _
  rw [ha,map_smul,LinearEquiv.apply_symm_apply]

end
end GI.LogSquared.Classical.Twist.Data.Symplectic
