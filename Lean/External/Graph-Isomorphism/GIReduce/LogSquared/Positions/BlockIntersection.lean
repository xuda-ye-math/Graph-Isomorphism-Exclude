module

public import GIReduce.LogSquared.Positions.BlockStable

@[expose] public section

/-!
# The common cut embeds the intersection image into a cyclic semisimple top
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module
variable {A Z : Type} [Ring A] [AddCommGroup Z] [Module A Z]
    {C B X Y : Submodule A Z}

abbrev radical (A Z : Type) [Ring A] [AddCommGroup Z] [Module A Z] :=
  Ring.jacobson A • (⊤ : Submodule A Z)

abbrev cut (B : Submodule A Z) := radical A Z ⊓ B

theorem at_top (hb : Ring.jacobson A • B = ⊥) (hx : X ⊔ B = ⊤) :
    radical A Z = Ring.jacobson A • X := by
  rw [radical,← hx,Submodule.smul_sup,hb,sup_bot_eq]

theorem cut_le (hb : Ring.jacobson A • B = ⊥) (hx : X ⊔ B = ⊤) :
    cut B ≤ X ⊓ B := by
  rw [cut,at_top hb hx]
  exact inf_le_inf_right _ Submodule.smul_le_right

def slice (B X : Submodule A Z) := (X ⊓ B).map (cut B).mkQ

def intoTop (B X : Submodule A Z) :
    slice B X →ₗ[A] (Z ⧸ radical A Z) :=
  (project (show cut B ≤ radical A Z from inf_le_left)).domRestrict (slice B X)

theorem intoTop_inj : Function.Injective (intoTop B X) :=
  faithful inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right))

theorem semisimple_top :
    Ring.jacobson A • (⊤ : Submodule A (Z ⧸ radical A Z)) = ⊥ := by
  have he : (⊤ : Submodule A Z).map (radical A Z).mkQ = ⊤ :=
    (Submodule.map_mkQ_eq_top _ _).mpr (sup_top_eq _)
  rw [← he, ← Submodule.map_smul'']
  apply eq_bot_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

theorem intoTop_range {x : Z} (hx : X = Submodule.span A {x}) :
    (intoTop B X).range ≤ Submodule.span A {(radical A Z).mkQ x} := by
  have he : X.map (radical A Z).mkQ = Submodule.span A {(radical A Z).mkQ x} := by
    rw [hx, Submodule.map_span, Set.image_singleton]
  rw [← he]
  rintro _ ⟨⟨_,y,hy,rfl⟩,rfl⟩
  exact ⟨_, hy.1, rfl⟩

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

