module

public import GIReduce.LogSquared.Positions.TreeCutThin

@[expose] public section

/-!
# The free columns are precisely the kernel of projection to the quotient
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]

variable (W) (S : Submodule F V)

def columnProjection : (W →ₗ[F] V) →ₗ[F] (W →ₗ[F] V ⧸ S) where
  toFun b := S.mkQ.comp b
  map_add' b c := LinearMap.ext fun w => map_add S.mkQ (b w) (c w)
  map_smul' a b := LinearMap.ext fun w => map_smul S.mkQ a (b w)

def freeSpace := (columnProjection W S).ker

theorem column_onto : Function.Surjective (columnProjection W S) := by
  intro y
  exact Module.projective_lifting_property S.mkQ y S.mkQ_surjective

variable {W}

theorem free_iff (b : W →ₗ[F] V) : b ∈ freeSpace W S ↔ ∀ w, b w ∈ S := by
  rw [freeSpace,LinearMap.mem_ker]
  exact ⟨fun h w => (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.congr_fun h w),
    fun h => LinearMap.ext fun w => (Submodule.Quotient.mk_eq_zero S).mpr (h w)⟩

theorem free_factor (x : R →ₗ[F] V) (b : W →ₗ[F] V) :
    b ∈ freeSpace W x.range ↔ ∃ d : W →ₗ[F] R, x.comp d = b := by
  rw [free_iff]
  constructor
  · intro h
    obtain ⟨d,hd⟩ := Module.projective_lifting_property x.rangeRestrict
      (b.codRestrict x.range h) x.surjective_rangeRestrict
    exact ⟨d,LinearMap.ext (fun w => congrArg Subtype.val (LinearMap.congr_fun hd w))⟩
  rintro ⟨d,rfl⟩ w
  exact ⟨d w,rfl⟩

def residualColumns (W : Type) [AddCommGroup W] [Module F W] (S : Submodule F V) :=
  LinearMap.quotKerEquivOfSurjective (columnProjection W S) (column_onto W S)

theorem residual_rank [FiniteDimensional F W] :
    finrank F ((W →ₗ[F] V) ⧸ freeSpace W S) = finrank F W * finrank F (V ⧸ S) :=
  (residualColumns W S).finrank_eq.trans (Stack.charge (V := V ⧸ S) (F := F) W)

end Cut

end Mixed
end GI.LogSquared.Positions
end

