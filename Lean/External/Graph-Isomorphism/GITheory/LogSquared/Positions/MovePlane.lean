module

public import GITheory.LogSquared.Positions.MovePad
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

@[expose] public section

/-!
# Three generators per plane and a field-size payment
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Pack
open Matrix Equiv GI.ClassicalGroup
open scoped MatrixGroups
variable {F E T : Type} [Field F] [Field E] [Group T] {r n : ℕ}


open GI.Simple

theorem three (E : Type) [Field E] [Finite E] :
    Blocks.Short (⊤ : Subgroup SL(2,E)) Family.cap := by
  obtain ⟨z,hz⟩ := IsCyclic.exists_monoid_generator (α := Eˣ)
  let h : (0 : Fin 2) ≠ 1 := by decide
  let x := SpecialLinearGroup.transvection h (1 : E)
  let y := SpecialLinearGroup.transvection h.symm (1 : E)
  let d := LinearRoot.diag h z
  let s := [x,y,d]
  refine ⟨s,top_unique (fun g _ => ?_),le_trans (by decide : 3 ≤ 20282) Family.large_cap⟩
  exact LinearRoot.rank_two (listGroup s) hz
    (subset_closure (show x ∈ s by simp [s]))
    (subset_closure (show y ∈ s by simp [s]))
    (subset_closure (show d ∈ s by simp [s])) g

def axis (u : SpecialLinearGroup (Rows r) F →* T)
    (e : SL(2,E) →* SpecialLinearGroup Four F) (i : Fin r) : SL(2,E) →* T :=
  u.comp ((diag r).comp ((MonoidHom.mulSingle (fun _ => SpecialLinearGroup Four F) i).comp e))

def planes (u : SpecialLinearGroup (Rows r) F →* T) (hu : Injective u)
    (e : SL(2,E) →* SpecialLinearGroup Four F) (he : Injective e) :
    Blocks T (fun _ : Fin r => SL(2,E)) (fun _ => PSL(2,E)) where
  put := axis u e
  faithful i := hu.comp (diag_injective.comp
    ((show Injective (MonoidHom.mulSingle (fun _ : Fin r => SpecialLinearGroup Four F) i) from by
      intro x y h
      simpa only [MonoidHom.mulSingle_apply,Pi.mulSingle_eq_same] using congrFun h i).comp he))
  commute := fun i j h x y =>
    ((Pi.mulSingle_commute (f := fun _ : Fin r => SpecialLinearGroup Four F) h (e x) (e y)).map
      (diag r)).map u
  read _ := QuotientGroup.mk' _
  onto _ := QuotientGroup.mk'_surjective _
  central _ := QuotientGroup.ker_mk' _

theorem rotate (u : SpecialLinearGroup (Rows r) F →* T) (hu : Injective u)
    (e : SL(2,E) →* SpecialLinearGroup Four F) (he : Injective e) (σ : Perm (Fin r)) :
    (planes u hu e he).Rotates (u (mover F σ)) σ := by
  intro i
  rw [← MonoidHom.range_comp]
  apply congrArg MonoidHom.range
  apply MonoidHom.ext
  intro x
  change u (mover F σ) * u (diag r (Pi.mulSingle i (e x))) * (u (mover F σ))⁻¹ =
    u (diag r (Pi.mulSingle (σ i) (e x)))
  rw [← map_inv,← map_mul,← map_mul]
  exact congrArg u (shift_one σ i (e x))

theorem field_price [Finite E] [IsSimpleGroup PSL(2,E)] :
    Nat.card E ≤ minIndex PSL(2,E) ^ 2 := by
  let p := QuotientGroup.mk' (center SL(2,E))
  have h := LinearRoot.central (MonoidHom.id SL(2,E)) injective_id p
    (QuotientGroup.ker_mk' _).le
  have hd := embeds_minIndex PSL(2,E)
  exact (hd.field_size h (by decide)).trans (Models.double_degree hd)

end Pack
end Movement

end GI.LogSquared.Positions
end

