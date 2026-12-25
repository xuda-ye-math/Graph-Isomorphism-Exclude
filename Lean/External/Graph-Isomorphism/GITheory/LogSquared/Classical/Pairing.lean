module

public import GITheory.LogSquared.Classical.Natural
public import GITheory.LogSquared.Classical.Chart

@[expose] public section

/-!
# The prime-field dual of a finite column space

A functional on the coefficient field taking one to one identifies
columns with prime-field forms. Injectivity uses a single coordinate
and surjectivity follows by counting. There is no choice of roots
of unity in the representation field.
-/

namespace GI.LogSquared.Classical.Natural
open Matrix Module

variable {F ι : Type*} [Field F] [Fintype ι]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]

def form (l : Dual (ZMod p) F) (v : ι → F) : Dual (ZMod p) (ι → F) where
  toFun x := l (v ⬝ᵥ x)
  map_add' x y := by rw [dotProduct_add,map_add]
  map_smul' c x := by rw [dotProduct_smul,map_smul]; rfl

@[simp] theorem form_apply (l : Dual (ZMod p) F) (v x : ι → F) :
    form l v x = l (v ⬝ᵥ x) := rfl

theorem detect {l : Dual (ZMod p) F} (hl : l 1 = 1) :
    Function.Injective (form (ι := ι) l) := by
  classical
  intro v w he
  funext i
  by_contra h
  have hn := sub_ne_zero.mpr h
  let x : ι → F := Pi.single i (v i - w i)⁻¹
  have hz : l ((v i-w i)*(v i-w i)⁻¹) = 0 := by
    rw [sub_mul,map_sub,sub_eq_zero]
    simpa only [form_apply,x,dotProduct_single] using DFunLike.congr_fun he x
  rw [mul_inv_cancel₀ hn,hl] at hz
  exact one_ne_zero hz

variable [Finite F]

theorem represent {l : Dual (ZMod p) F} (hl : l 1 = 1) :
    Function.Bijective (form (ι := ι) l) := by
  let _ : Finite (Dual (ZMod p) (ι → F)) :=
    Finite.of_injective (fun f : Dual (ZMod p) (ι → F) => (f : (ι → F) → ZMod p))
      (fun _ _ h => LinearMap.ext (congrFun h))
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨detect hl,?_⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := Dual _ _),
    Subspace.dual_finrank_eq,← Module.natCard_eq_pow_finrank]

variable [DecidableEq ι] [Nontrivial ι]

theorem dual_transitive {f g : Dual (ZMod p) (ι → F)} (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ a : SpecialLinearGroup ι F, ∀ x : ι → F, g (a • x) = f x := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one (ZMod p) (one_ne_zero (α := F))
  obtain ⟨v,rfl⟩ := (represent hl).surjective f
  obtain ⟨w,rfl⟩ := (represent hl).surjective g
  have hv : v ≠ 0 := by rintro rfl; exact hf (LinearMap.ext fun x => by simp)
  have hw : w ≠ 0 := by rintro rfl; exact hg (LinearMap.ext fun x => by simp)
  obtain ⟨a,ha⟩ := transitive hw hv
  refine ⟨a.transpose,fun x => ?_⟩
  change l (w ⬝ᵥ (a.val.transpose *ᵥ x)) = l (v ⬝ᵥ x)
  rw [dotProduct_mulVec,vecMul_transpose]
  change l ((a • w) ⬝ᵥ x) = _
  rw [ha]

end GI.LogSquared.Classical.Natural
