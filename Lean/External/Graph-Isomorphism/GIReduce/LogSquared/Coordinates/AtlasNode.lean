module

public import GIReduce.LogSquared.Coordinates.AtlasRoster

@[expose] public section

/-!
# A scalar mixed node using the same position supports in both layouts
-/

namespace GI.LogSquared.Coordinates


noncomputable section
open GI.Position.Batches.Mixed GI.Vector.Coordinates Equiv
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    (A : Layout G X ι) (w : ι → ℕ) (u p : ℕ)

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

structure LineModel [DecidableEq X] (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  model : ProjectiveRight F A.ambient V
  one : ∀ x, model.act 1 x = x
  disjoint : ∀ I J : Finset X, Disjoint I J →
    ∀ g ∈ A.batch I, A.LocalOnly g → ∀ k ∈ A.batch J, A.LocalOnly k →
      ∀ x, model.act g (model.act k x) = model.act k (model.act g x)

namespace Atlas
variable {A w u p} (D : Atlas A w u p)

variable [DecidableEq X]

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel A F V)

theorem supports {I : Finset X} {g : D.lifted.ambient} (hg : g ∈ D.lifted.batch I) :
    D.projection g ∈ A.batch I := by
  apply (within_iff _ _ _).mpr
  intro x hx
  have hh := (within_iff D.lifted.action _ _).mp hg x hx
  refine ⟨hh.1,?_⟩
  change D.read (A.color x) (g.val.base x) = 1
  exact (congrArg (D.read (A.color x)) hh.2).trans (map_one _)

def pulled : LineModel D.lifted F V where
  model := M.model.comap D.projection
  one v := by
    change M.model.act (D.projection 1) v = v
    rw [map_one,M.one]
  disjoint I J hij g hg lg k hk lk :=
    M.disjoint I J hij _ (D.supports hg) lg _ (D.supports hk) lk

def rightScalars (F : Type) [Field F] : Fᵐᵒᵖ →+* F where
  toFun := unop
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := mul_comm _ _

local instance rightModule : Module Fᵐᵒᵖ V :=
  Module.compHom V (rightScalars F)

local instance rightTower : IsScalarTower F Fᵐᵒᵖ V :=
  ⟨fun c r x => mul_smul c (unop r) x⟩

def context : Context F D.lifted.ambient V F where
  action := (D.pulled M).model
  one := (D.pulled M).one
  commutes g x c := map_smul ((D.pulled M).model.act g) c x

variable [DecidableEq G] [Fintype ι] {r n : ℕ}
    (h : LinearLayout A w u r p) (s : List A.ambient)
    (e : Basis (Fin n) F V) (v z : V)

def node : Node.{0} D.Base ι D.lifted.Point F (r^2) where
  X := X
  A := D.lifted
  L := D.subgroup s
  η := (D.subgroup s).subtype
  R := D.presentation h s
  V := V
  C := F
  D := D.context M
  hc := (D.pulled M).disjoint
  x := v
  y := z
  n := n
  m := 1
  b := e
  a := Basis.singleton (Fin 1) F

end Atlas
end
end GI.LogSquared.Coordinates

