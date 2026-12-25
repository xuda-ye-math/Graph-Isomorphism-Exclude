module

public import GIReduce.LogSquared.Positions.BlockSumTail

@[expose] public section

/-!
# Consecutive quotients convert the old transporter into an exact sum condition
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

variable {k G : Type} [Field k] [Group G] [Module k Z]

namespace Cover
variable (U : Cover A k G Z) [Algebra k A] [IsScalarTower k A Z]

variable (X Y : Submodule A Z) (j : ℕ)

def approx := {g | U.move X g ⊔ stage A Z j = Y ⊔ stage A Z j}

abbrev atDepth := U.quotient (U.stable_stage j)

abbrev shadow (X : Submodule A Z) (j : ℕ) := X.map (stage A Z j).mkQ

omit [Algebra k A] [IsScalarTower k A Z] in
theorem approx_zero : U.approx X Y 0 = Set.univ := by
  ext g
  simp [approx,stage_zero]

omit [IsScalarTower k A Z] in
theorem approx_end [Module.Finite k A] :
    U.approx X Y (finrank k A) = {g | U.move X g = Y} := by
  ext g
  simp only [approx, Set.mem_ofPred_eq, stage_end A Z k, sup_bot_eq]

theorem shadow_iff (P Q : Submodule A Z) :
    shadow P j = shadow Q j ↔ P ⊔ stage A Z j = Q ⊔ stage A Z j := by
  constructor
  · intro he
    have h := congrArg (Submodule.comap (stage A Z j).mkQ) he
    rwa [shadow,shadow,Submodule.comap_map_eq,Submodule.comap_map_eq,Submodule.ker_mkQ] at h
  · intro he
    have ht (R : Submodule A Z) : (R ⊔ stage A Z j).map (stage A Z j).mkQ = shadow R j := by
      rw [Submodule.map_sup, show (stage A Z j).map (stage A Z j).mkQ = ⊥ from ?_,sup_bot_eq]
      · apply eq_bot_iff.mpr
        rintro _ ⟨x,hx,rfl⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr hx
    rw [← ht,← ht Q,he]

theorem exact_shadow :
    U.approx X Y j = {g | (U.atDepth j).move (shadow X j) g = shadow Y j} := by
  ext g
  simp only [approx,Set.mem_ofPred_eq,atDepth,shadow,U.quotient_move]
  exact (shadow_iff j _ _).symm

theorem stable_layer :
    (U.atDepth (j+1)).Stable (layer A Z j) := by
  intro g
  rw [layer,atDepth,U.quotient_move,U.stable_stage j g]

theorem previous :
    U.approx X Y j = {g | (U.atDepth (j+1)).move (shadow X (j+1) ⊔ layer A Z j) g =
      shadow Y (j+1) ⊔ layer A Z j} := by
  ext g
  simp only [approx,Set.mem_ofPred_eq,move_sup,atDepth,shadow,layer,
    U.quotient_move,U.stable_stage j g,← Submodule.map_sup]
  exact (recover (decreasing A Z j |>.trans le_sup_right)
    (decreasing A Z j |>.trans le_sup_right)).symm

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

