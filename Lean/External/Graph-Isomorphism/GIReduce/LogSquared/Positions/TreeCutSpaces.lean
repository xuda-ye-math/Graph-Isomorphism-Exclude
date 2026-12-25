module

public import GIReduce.LogSquared.Positions.TreePassiveRoundDirectPlan
public import GIReduce.LogSquared.Positions.BlockSumTail
public import GIReduce.LogSquared.Positions.BlockSectionEntry

@[expose] public section

/-!
# Two ordinary projective comparisons for the quotient and the intersection
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (U : Blocks.Sections.Cover F F G V) {B X Y : Submodule F V} (hb : U.Stable B)

def coverOf (ρ : ProjectiveRight F G V) : Blocks.Sections.Cover F F G V where
  act := ρ.act
  twist _ := RingEquiv.refl _
  compatible g a x := map_smul (ρ.act g) a x
  unit := ρ.act_mul

def projective : ProjectiveRight F G V where
  act := U.act
  act_mul := U.unit

def labels (X Y : Submodule F V) := {g | U.move X g = Y}

theorem labels_eq : labels U X Y = {g | (projective U).subspaces.act X g = Y} := by
  ext g
  exact Iff.rfl

def slice (X : Submodule F V) (B : Submodule F V) := (X ⊓ B).submoduleOf B

theorem slice_labels :
    labels (U.inside hb) (slice X B) (slice Y B) = labels U (X ⊓ B) (Y ⊓ B) := by
  ext g
  exact U.inside_iff hb inf_le_right inf_le_right g

theorem sum_iff (X Y B : Submodule F V) :
    X.map B.mkQ = Y.map B.mkQ ↔ X ⊔ B = Y ⊔ B := by
  constructor
  · intro h
    have he := congrArg (Submodule.comap B.mkQ) h
    rwa [Submodule.comap_map_eq,Submodule.comap_map_eq,Submodule.ker_mkQ] at he
  intro h
  have h' := congrArg (Submodule.map B.mkQ) h
  have hz : B.map B.mkQ = ⊥ := by
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero B).mpr hx
  rwa [Submodule.map_sup,Submodule.map_sup,hz,sup_bot_eq,
    sup_bot_eq] at h'

theorem sum_labels :
    labels (U.quotient hb) (X.map B.mkQ) (Y.map B.mkQ) = labels U (X ⊔ B) (Y ⊔ B) := by
  ext g
  simp only [labels,Set.mem_ofPred_eq,U.quotient_move,sum_iff,U.move_sup,hb g]

end Cut

end Mixed
end GI.LogSquared.Positions
end

