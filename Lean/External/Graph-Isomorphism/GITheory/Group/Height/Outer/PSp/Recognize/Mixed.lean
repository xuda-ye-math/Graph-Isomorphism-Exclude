module

public import GITheory.Group.Height.Outer.PSp.Recognize.Fixed
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Mixed shears in the radical stabilizer

The product of three transvections below is additive in the
parameter. If one direction lies in the radical and is perpendicular
to the other, the product preserves the radical. This gives a test
for vanishing of the displacement quadratic form.
-/

namespace GI.Height.OuterBudget.Symp.Recognize

open GI.Symplectic

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {ℓ : E →ₗ[F] F}

open Module Submodule


variable {v y : E × E} {g : Sp ℓ}

def mixed (ℓ : E →ₗ[F] F) (v y : E × E) (c : F) : Sp ℓ :=
  scaled ℓ (v+y) c * (scaled ℓ v (-c) * scaled ℓ y (-c))

theorem mixed_apply (h : pair ℓ v y = 0) (c : F) (x : E × E) :
    (mixed ℓ v y c).val x =
      x + (c * pair ℓ v x) • y + (c * pair ℓ y x) • v := by
  have h' : pair ℓ y v = 0 := form_refl ℓ _ _ h
  simp only [mixed,Symplectic.mul_apply,scaled_apply,pair_add,pair_smul,pair_self,add_pair,h,h',
    mul_zero,add_zero]
  module

theorem mixed_add (h : pair ℓ v y = 0) (c d : F) :
    mixed ℓ v y (c+d) = mixed ℓ v y c * mixed ℓ v y d := by
  have h' : pair ℓ y v = 0 := form_refl ℓ _ _ h
  apply Symplectic.ext
  intro x
  simp only [Symplectic.mul_apply,mixed_apply h,pair_add,pair_smul,pair_self,h,h',mul_zero,add_zero]
  module

theorem mixed_stable (h : pair ℓ v y = 0) (hy : y ∈ radical g)
    (c : F) (x : E × E) (hx : x ∈ radical g) : (mixed ℓ v y c).val x ∈ radical g := by
  rw [mixed_apply h,mem_perp_left (radical_perp hy) hx,mul_zero,zero_smul,add_zero]
  exact (radical g).add_mem hx ((radical g).smul_mem _ hy)

theorem quadratic_test [Finite (Sp ℓ)] (hc : count g (radical g) < Nat.card F)
    (h : pair ℓ v y = 0) (hy : y ∈ radical g) (hy' : y ≠ 0) :
    pair ℓ v (delta g v) = 0 := by
  obtain ⟨c,hn,he⟩ := commuting_member hc (mixed ℓ v y) (mixed_add h) (mixed_stable h hy)
  have h' : pair ℓ y v = 0 := form_refl ℓ _ _ h
  have hp : pair ℓ y (g.val v) = 0 := by
    have he' := preserve g y v
    rwa [(mem_radical.mp hy).1,h'] at he'
  have ht := congrArg (fun a : Sp ℓ => a.val v) he
  simp only [Symplectic.mul_apply,mixed_apply h,pair_self,h',hp,mul_zero,zero_smul,add_zero] at ht
  have hx := add_left_cancel (ht.trans (add_zero _).symm)
  have ht' := (mul_eq_zero.mp ((smul_eq_zero.mp hx).resolve_right hy')).resolve_left hn
  rwa [apply_delta g v,pair_add,pair_self,zero_add] at ht'

end GI.Height.OuterBudget.Symp.Recognize
