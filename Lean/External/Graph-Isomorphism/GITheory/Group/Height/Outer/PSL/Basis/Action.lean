module

public import GITheory.Group.Height.Outer.PSL.Basis.Diagonal

@[expose] public section

/-!
# Rank-one action in the recovered basis
-/

namespace GI.Height.OuterBudget.Star

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]

theorem Ray.axis_action (r : Ray F V) (B : Module.Basis ι F V)
    (p : ι → Module.Dual F V) (diag : ∀ i j, p i (B j) = 0 ↔ i ≠ j)
    (i j : ι) (hv : ∀ k, k ≠ i → p k r.v = 0)
    (hf : ∀ k, k ≠ j → r.f (B k) = 0) :
    ∃ c : F, c ≠ 0 ∧ ∀ t, r.f t • r.v = (c * B.repr t j) • B i := by
  have e := axis_vector B p diag i r.v hv
  have h1 : B.repr r.v i ≠ 0 := by
    intro h
    rw [h,zero_smul] at e
    exact r.v_ne e
  have h2 : r.f (B j) ≠ 0 := by
    intro h
    apply r.f_ne
    apply LinearMap.ext
    intro t
    rw [axis_functional B r.f j hf,h,mul_zero,LinearMap.zero_apply]
  refine ⟨r.f (B j) * B.repr r.v i, mul_ne_zero h2 h1, ?_⟩
  intro t
  rw [axis_functional B r.f j hf t]
  calc
    _ = (B.repr t j * r.f (B j)) • (B.repr r.v i • B i) :=
      congrArg ((B.repr t j * r.f (B j)) • ·) e
    _ = _ := by rw [smul_smul,mul_assoc,mul_comm]

end GI.Height.OuterBudget.Star
