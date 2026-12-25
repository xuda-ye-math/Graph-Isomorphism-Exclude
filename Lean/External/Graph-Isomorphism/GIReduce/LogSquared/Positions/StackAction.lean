module
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

public import GIReduce.Position.Batches.Mixed
public import GIReduce.Auxiliary.Input

@[expose] public section

/-!
# Projective transport on a stack with the full change-of-basis algebra
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite
namespace Stack
variable {F S V R : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [AddCommGroup R] [Module F R]

def pre : (End F R)ᵐᵒᵖ →ₐ[F] End F (R →ₗ[F] V) where
  toFun a :=
    { toFun := fun T => T.comp a.unop
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := by
    ext T v
    exact map_zero T
  map_add' a b := by
    ext T v
    exact map_add T (a.unop v) (b.unop v)
  commutes' c := by
    ext T v
    exact map_smul T c v

scoped instance right : Module (End F R)ᵐᵒᵖ (R →ₗ[F] V) :=
  Module.compHom _ (pre (F := F) (V := V) (R := R)).toRingHom

scoped instance tower : IsScalarTower F (End F R)ᵐᵒᵖ (R →ₗ[F] V) :=
  ⟨fun c a T => LinearMap.ext (fun v => map_smul T c (a.unop v))⟩

variable (R) (ρ : ProjectiveRight F S V)

def action : ProjectiveRight F S (R →ₗ[F] V) where
  act g := (ρ.act g).congrRight
  act_mul g h := by
    obtain ⟨c,hc⟩ := ρ.act_mul g h
    exact ⟨c,fun T => LinearMap.ext (fun v => hc (T v))⟩

def context (h : ∀ x, ρ.act 1 x = x) : Context F S (R →ₗ[F] V) (End F R) where
  action := action R ρ
  one T := LinearMap.ext (fun v => h (T v))
  commutes _ _ _ := rfl

theorem charge [Module.Finite F R] :
    finrank F (R →ₗ[F] V) = finrank F R * finrank F V :=
  finrank_linearMap F F R V

end Stack

end Mixed
end GI.LogSquared.Positions
end

