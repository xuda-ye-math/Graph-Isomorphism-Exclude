module

public import GIReduce.LogSquared.Positions.TreeCutCornerPreserve

@[expose] public section

/-!
# Both diagonal entries of a triangular unit are invertible
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]
variable {R W : Type} [AddCommGroup R] [Module F R] [AddCommGroup W] [Module F W]

structure Triangular (F R W : Type) [Field F] [AddCommGroup R] [Module F R]
    [AddCommGroup W] [Module F W] where
  a : (End F R)ˣ
  e : W ≃ₗ[F] W
  d : W →ₗ[F] R

def IsTriangle (u : columnRing F R W) (t : Triangular F R W) : Prop :=
  (∀ x, u.unop (x,0) = (t.a.val x,0)) ∧ (∀ y, u.unop (0,y) = (t.d y,t.e y))

theorem triangular_unit [FiniteDimensional F R] [FiniteDimensional F W]
    (u : (columnRing F R W)ˣ) (hp : ∀ x, (u.val.unop (x,0)).2 = 0) :
    ∃ t : Triangular F R W, IsTriangle u.val t := by
  let f := u.val.unop
  let a := (LinearMap.fst F R W).comp (f.comp (LinearMap.inl F R W))
  let d := (LinearMap.fst F R W).comp (f.comp (LinearMap.inr F R W))
  let e := (LinearMap.snd F R W).comp (f.comp (LinearMap.inr F R W))
  have hb : Function.Bijective f :=
    (LinearMap.GeneralLinearGroup.toLinearEquiv (Units.opEquiv u).unop).bijective
  have hi : Function.Injective a := by
    intro x y he
    have hx : f (x,0) = f (y,0) := Prod.ext he ((hp x).trans (hp y).symm)
    exact congrArg Prod.fst (hb.1 hx)
  have hs : Function.Surjective e := by
    intro y
    obtain ⟨⟨x,z⟩,he⟩ := hb.2 (0,y)
    refine ⟨z,?_⟩
    have eq := congrArg Prod.snd he
    rw [show (x,z) = (x,0) + (0,z) by simp,map_add,Prod.snd_add,show (f (x,0)).2 = 0 from hp x,
      zero_add] at eq
    exact eq
  obtain ⟨v,hv⟩ := (LinearMap.isUnit_iff_ker_eq_bot a).mpr (LinearMap.ker_eq_bot.mpr hi)
  let w := LinearEquiv.ofBijective e ⟨(LinearMap.injective_iff_surjective).mpr hs,hs⟩
  refine ⟨⟨v,w,d⟩,fun x => Prod.ext ?_ (hp x),fun _ => rfl⟩
  exact congrArg (fun z : End F R => z x) hv.symm

end Cut

end Mixed
end GI.LogSquared.Positions
end

