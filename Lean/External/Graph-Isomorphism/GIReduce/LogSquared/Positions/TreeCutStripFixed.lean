module

public import GIReduce.LogSquared.Positions.TreeCutStripOrbit

@[expose] public section

/-!
# Derive the fixed-offset property from the two orbit laws
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]
variable (A : Strip F G V W) (u : G → (R →ₗ[F] V))
variable (ho : OrbitLaws A u)

theorem undo_first (x : R →ₗ[F] V) (a : (End F R)ˣ) (h : x.comp a.val = 0) : x = 0 := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (LinearMap.GeneralLinearGroup.toLinearEquiv a).surjective v
  exact LinearMap.congr_fun h w

theorem row_origin (g : G) : rowMove A u 0 g = (u g,A.offset g) := by
  simp [rowMove,leading,run_zero]

include ho in
theorem origin_one : rowMove A u 0 1 = 0 := by
  obtain ⟨a,d,h⟩ := ho.one 0
  have hz := undo_first (rowMove A u 0 1).1 a (congrArg Prod.fst h)
  have hr : (rowMove A u 0 1).2 + (rowMove A u 0 1).1.comp d = 0 :=
    congrArg Prod.snd h
  rw [hz,LinearMap.zero_comp,add_zero] at hr
  exact Prod.ext hz hr

include ho in
theorem origin_unique (g : G) {n : Arrays F R W V} (h : rowHit A u 0 n g) :
    n = rowMove A u 0 g := by
  have retract (m : Arrays F R W V) (hm : rowHit A u 0 m g) : rowMove A u m g⁻¹ = 0 := by
    have he := ho.mul hm (row_hit A u m g⁻¹)
    rw [mul_inv_cancel] at he
    obtain ⟨a,d,hd⟩ := he
    rw [origin_one A u ho,pure_zero] at hd
    exact hd.symm
  exact row_injective A u g⁻¹ ((retract n h).trans (retract _ (row_hit A u 0 g)).symm)

include ho in
theorem origin_fixed (g : G) (a : (End F R)ˣ) (d : W →ₗ[F] R) :
    pureMove (u g,A.offset g) a d = (u g,A.offset g) := by
  rw [← row_origin]
  exact origin_unique A u ho g ⟨a,d,rfl⟩

include ho in
theorem pure_trivial (g : G) (hg : u g ≠ 0) (m : Arrays F R W V)
    (a : (End F R)ˣ) (d : W →ₗ[F] R) : pureMove m a d = m := by
  have hf : ∀ c : (End F R)ˣ, (u g).comp c.val = u g :=
    fun c => congrArg Prod.fst (origin_fixed A u ho g c 0)
  have hz : A.offset g + (u g).comp d = A.offset g :=
    congrArg Prod.snd (origin_fixed A u ho g 1 d)
  rw [no_units _ hg hf a,no_shear _ hg hf d (add_left_cancel (hz.trans (add_zero _).symm)),
    pure_one]

end Cut

end Mixed
end GI.LogSquared.Positions
end

