module

public import GIReduce.LogSquared.Coordinates.PlaneStart

@[expose] public section

/-! # Describe a residual quadratic space by its embedding into the input -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Orthogonal GI.LogSquared.Models GI.LogSquared.Classical
open GI.FiniteAlgebra Module
namespace PlaneScan
variable {F : Type} [Field F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}

structure Stage (A : Matrix (Fin n) (Fin n) F) where
  W : Type
  [add : AddCommGroup W]
  [module : Module F W]
  [finite : Finite W]
  Q : QuadraticForm F W
  regular : Q.polarBilin.Nondegenerate
  table : CoverTable W
  embed : W →ₗ[F] (Fin n → F)
  value : ∀ x, quadratic A (embed x) = Q x
  back : omegaGroup Q →* omegaGroup (quadratic A)
  row : ∀ x v g, Polar.IsRow Q x v g → Polar.IsRow (quadratic A) (embed x) (embed v) (back g)

attribute [instance] Stage.add Stage.module Stage.finite

namespace Stage

def initial [Fintype F] (s : CoverTable F) (h : (quadratic A).polarBilin.Nondegenerate) :
    Stage A where
  W := Fin n → F
  Q := quadratic A
  regular := h
  table := start s n
  embed := LinearMap.id
  value _ := rfl
  back := MonoidHom.id _
  row _ _ _ hg := hg

variable (S : Stage A)

def dim := finrank F S.W

theorem initial_dim [Fintype F] (s : CoverTable F) (h : (quadratic A).polarBilin.Nondegenerate) :
    (initial s h).dim = n := by
  change finrank F (Fin n → F) = n
  rw [finrank_pi,Fintype.card_fin]

variable [DecidableEq F] [Finite F]

def plane (h : 3 ≤ S.dim) : Plane S.Q :=
  first S.Q S.table.rows S.table.all S.regular h

def after (P : Plane S.Q) : Stage A where
  W := P.rest
  Q := P.tail
  regular := GI.Height.OuterBudget.Quad.Levi.tail_nondeg P S.regular
  table := residual P S.table
  embed := S.embed.comp P.rest.subtype
  value x := S.value x.val
  back := S.back.comp (Polar.extend P)
  row x v _ hg := S.row x.val v.val _ (Polar.extend_row P hg)

omit [Finite F] in
theorem after_dim (P : Plane S.Q) : (S.after P).dim + 2 = S.dim := by
  change finrank F P.rest + 2 = finrank F S.W
  have := P.dimension
  omega

end Stage
end PlaneScan
end GI.LogSquared.Coordinates.Native
end
