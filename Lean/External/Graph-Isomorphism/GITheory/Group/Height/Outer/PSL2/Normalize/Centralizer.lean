module

public import GITheory.Group.Height.Outer.PSL2.Root

@[expose] public section

/-!
# Recognizing both root groups under automorphisms

In two dimensions the centralizer of any nonidentity transvection is
its root group. Thus the intrinsic orbit of one such element suffices to
conjugate the entire root group, including over a field of characteristic two.
-/

namespace GI.Height.OuterBudget.RankTwo.Normalize

open Matrix Matrix.SpecialLinearGroup GI.LinearRoot
open scoped MatrixGroups

variable {F : Type*} [Field F] {i j : Fin 2}

local notation "π" => proj (Fin 2) F
local notation "u" => SpecialLinearGroup.transvection

theorem commute_unit (g : SL(2,F)) (hij : i ≠ j) {a : F} (ha : a ≠ 0)
    (h : Commute g (u hij a)) : Commute g (u hij (1 : F)) := by
  have he := congrArg (fun m : SL(2,F) => m.val) h.eq
  rw [coe_mul,coe_mul,transvection_coe,mul_add,add_mul,mul_one,one_mul] at he
  have hx := congrArg (fun z => a⁻¹ • z) (add_left_cancel he)
  have hs : single i j a = a • single i j (1 : F) := by simp [Matrix.smul_single]
  rw [hs,Matrix.mul_smul,Matrix.smul_mul,inv_smul_smul₀ ha,inv_smul_smul₀ ha] at hx
  apply Subtype.ext
  rw [coe_mul,coe_mul,transvection_coe,mul_add,add_mul,mul_one,one_mul,hx]

theorem central [Finite F] (z : PSL(2,F)) (hij : i ≠ j) {a : F} (ha : a ≠ 0)
    (h : Commute z (π (u hij a))) : ∃ b : F, z = π (u hij b) := by
  obtain ⟨g,rfl⟩ := proj_surj z
  have hu := (commute_unit g hij ha (commute_lift g hij a h)).map π
  apply centralizer _ hij
  · intro k hk
    have : k = j := by omega
    subst k
    exact hu
  · intro k hk
    have : k = i := by omega
    subst k
    exact hu

theorem one_side [Finite F] (e : MulAut PSL(2,F)) (hij : i ≠ j) :
    ∃ t : PSL(2,F), ∀ a : F, ∃ b : F, (MulAut.conj t * e) (π (u hij a)) = π (u hij b) := by
  obtain ⟨x,hx,ht⟩ := root_orbit (F := F) hij
  obtain ⟨t,y,hy⟩ := ht e
  let f := MulAut.conj t * e
  change f (π (u hij x)) = π (u hij y) at hy
  have hn : y ≠ 0 := by
    intro h
    rw [h,transvection_coeff_zero,map_one] at hy
    have h1 := f.injective (hy.trans (map_one f).symm)
    exact hx (survives _ _ ((QuotientGroup.eq_one_iff _).mp h1))
  refine ⟨t,fun a => central _ hij hn ?_⟩
  rw [← hy]
  apply Commute.map _ f
  apply Commute.map _ π
  show u hij a * u hij x = u hij x * u hij a
  rw [← LinearRoot.add,← LinearRoot.add,add_comm]

end GI.Height.OuterBudget.RankTwo.Normalize
