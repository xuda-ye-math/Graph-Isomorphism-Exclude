module

public import GIReduce.LogSquared.Positions.TreeCutTopLocal

@[expose] public section

/-!
# The units congruent to one in a column ideal are exactly triangular corrections
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]
open MulOpposite

abbrev columnRing (F R W : Type) [Field F] [AddCommGroup R] [Module F R]
    [AddCommGroup W] [Module F W] := (End F (R × W))ᵐᵒᵖ

def cornerIdeal (F R W : Type) [Field F] [AddCommGroup R] [Module F R]
    [AddCommGroup W] [Module F W] : Ideal (columnRing F R W) where
  carrier := {c | ∀ z, (c.unop z).2 = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro c d hc hd z
    exact (congrArg₂ (· + ·) (hc z) (hd z)).trans (zero_add _)
  smul_mem' a _ hc z := hc (a.unop z)

def triangle (a : End F R) (d : W →ₗ[F] R) : End F (R × W) :=
  (a.coprod d).prod (LinearMap.snd F R W)

theorem triangle_injective (a : (End F R)ˣ) (d : W →ₗ[F] R) :
    Function.Injective (triangle a.val d) := by
  intro x y e
  have eq := congrArg Prod.snd e
  change x.2 = y.2 at eq
  have h : a.val x.1 + d x.2 = a.val y.1 + d y.2 := congrArg Prod.fst e
  rw [eq] at h
  exact Prod.ext ((LinearMap.GeneralLinearGroup.toLinearEquiv a).injective (add_right_cancel h)) eq

theorem corner_iff (c : columnRing F R W) :
    c - 1 ∈ cornerIdeal F R W ↔ ∀ z, (c.unop z).2 = z.2 :=
  forall_congr' fun _ => sub_eq_zero

theorem triangle_of_corner [FiniteDimensional F R] (c : (columnRing F R W)ˣ)
    (hc : c.val - 1 ∈ cornerIdeal F R W) :
    ∃ (a : (End F R)ˣ) (d : W →ₗ[F] R), c.val.unop = triangle a.val d := by
  let f := (LinearMap.fst F R W).comp c.val.unop
  let a := f.comp (LinearMap.inl F R W)
  let d := f.comp (LinearMap.inr F R W)
  have hs := (corner_iff c.val).mp hc
  have hi : Function.Injective c.val.unop :=
    (LinearMap.GeneralLinearGroup.toLinearEquiv (Units.opEquiv c).unop).injective
  have hin : Function.Injective a := by
    intro x y h
    have e : c.val.unop (x,0) = c.val.unop (y,0) := Prod.ext h
      ((hs (x,0)).trans (hs (y,0)).symm)
    exact congrArg Prod.fst (hi e)
  obtain ⟨u,hu⟩ := (LinearMap.isUnit_iff_ker_eq_bot a).mpr (LinearMap.ker_eq_bot.mpr hin)
  refine ⟨u,d,?_⟩
  rw [hu]
  apply LinearMap.ext
  intro v
  refine Prod.ext ?_ (hs v)
  change f v = f (v.1,0) + f (0,v.2)
  rw [← map_add]
  simp

end Cut

end Mixed
end GI.LogSquared.Positions
end

