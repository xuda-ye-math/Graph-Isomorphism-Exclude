module

public import GIReduce.LogSquared.Positions.BlockCover

@[expose] public section

/-!
# Both quotient lifts are induced from one row action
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

def down (hc : U.Stable C) (g : G) : (Z ⧸ C) ≃ₗ[k] (Z ⧸ C) :=
  Submodule.Quotient.equiv (C.restrictScalars k) (C.restrictScalars k) (U.act g)
    (SetLike.coe_injective (congrArg (fun P : Submodule A Z => (P : Set Z)) (hc g)))

theorem down_mk (hc : U.Stable C) (g : G) (z : Z) :
    U.down hc g (C.mkQ z) = C.mkQ (U.act g z) := rfl

theorem down_smul (hc : U.Stable C) (g : G) (a : A) (x : Z ⧸ C) :
    U.down hc g (a • x) = U.twist g a • U.down hc g x := by
  refine Submodule.Quotient.induction_on C x fun z => ?_
  change U.down hc g (a • C.mkQ z) = _ • U.down hc g (C.mkQ z)
  rw [← map_smul, U.down_mk, U.compatible, map_smul, U.down_mk]

theorem down_unit (hc : U.Stable C) (g h : G) {a : Aˣ}
    (ha : ∀ z, U.act (g*h) z = (a : A) • U.act h (U.act g z)) (x : Z ⧸ C) :
    U.down hc (g*h) x = (a : A) • U.down hc h (U.down hc g x) := by
  refine Submodule.Quotient.induction_on C x fun z => ?_
  change U.down hc (g*h) (C.mkQ z) = _ • U.down hc h (U.down hc g (C.mkQ z))
  rw [U.down_mk, ha, map_smul, U.down_mk, U.down_mk]

def lifts (h : C ≤ B) (hc : U.Stable C) (hb : U.Stable B) : Lifts k G (project h) where
  high := U.down hc
  low := U.down hb
  twist := U.twist
  high_smul := U.down_smul hc
  low_smul := U.down_smul hb
  square g z := Submodule.Quotient.induction_on C z (fun _ => rfl)
  unit g t := by
    obtain ⟨a,ha⟩ := U.unit g t
    exact ⟨a, U.down_unit hc g t ha, U.down_unit hb g t ha⟩

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

