module

public import GITheory.LogSquared.Polar.Restriction

@[expose] public section

/-!
# Standard paired coordinates in the full linear group
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix GI.LogSquared.Dense
open scoped MatrixGroups
variable {F : Type} [Field F] {k l m : ℕ} (σ : F ≃+* F) (δ : F)
variable {G : Type} [Group G]
variable {Z : Type} [AddCommGroup Z] [Module F Z]

abbrev Ambient (F Z : Type) [Field F] [AddCommGroup Z] [Module F Z] (l : ℕ) :=
  Whole F Z l ≃ₗ[F] Whole F Z l

variable (Z)

def upperMove (X : Square F l) : Ambient F Z l where
  toFun v := (v.1 + X *ᵥ v.2.1,v.2.1,v.2.2)
  invFun v := (v.1 - X *ᵥ v.2.1,v.2.1,v.2.2)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by simp [mulVec_add,add_add_add_comm]; rfl
  map_smul' a v := by simp [mulVec_smul,smul_add]; rfl

def lowerMove (X : Square F l) : Ambient F Z l where
  toFun v := (v.1,v.2.1 + X *ᵥ v.1,v.2.2)
  invFun v := (v.1,v.2.1 - X *ᵥ v.1,v.2.2)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by simp [mulVec_add,add_add_add_comm]
  map_smul' a v := by simp [mulVec_smul,smul_add]

def upperGroup (l : ℕ) : Shears F (Ambient F Z l) l where
  act X := upperMove Z (fold σ δ X)
  add X Y := by
    apply LinearEquiv.ext
    intro v
    simp [upperMove,map_add,add_mulVec,add_comm,add_left_comm]

def lowerGroup (l : ℕ) : Shears F (Ambient F Z l) l where
  act X := lowerMove Z (fold σ δ X)
  add X Y := by
    apply LinearEquiv.ext
    intro v
    simp [lowerMove,map_add,add_mulVec,add_comm,add_left_comm]

def standard (l : ℕ) (hs : Function.Involutive σ) : Chart F (Ambient F Z l) Z l where
  twist := σ
  twice := hs
  sign := δ
  rep := MonoidHom.id _
  faithful := Function.injective_id
  levi := GI.ClassicalGroup.block σ Z
  up := upperGroup σ δ Z l
  down := lowerGroup σ δ Z l
  diagonal _ _ _ _ := rfl
  upper _ _ _ _ := rfl
  lower _ _ _ _ := rfl

end GI.LogSquared.Polar
