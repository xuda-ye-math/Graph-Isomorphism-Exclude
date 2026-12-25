module

public import GITheory.LogSquared.Classical.Slide

@[expose] public section

/-!
# Discharging the chart hypotheses for a finite polar space
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}
open GI.Height.OuterBudget.Quad
variable [Finite F] [Finite W] (P : Plane Q) (hq : Q.polarBilin.Nondegenerate)
    (hd : 7 ≤ Module.finrank F W)

theorem slide_partner (c : P.rest) : (slide P hq hd c).val P.v =
    P.v + c.val + (-Q c.val) • P.u := by
  rw [slide_apply,P.dual,one_smul,((P.mem_rest _).mp c.property).2,zero_add,one_mul]

include hq hd in
theorem chart : Chart P := by
  constructor
  · intro t
    have ht := tail_regular P hq hd
    let _ : Nontrivial P.rest := Levi.tail_nontrivial P (by omega)
    obtain ⟨x,hx⟩ := exists_ne (0 : P.rest)
    obtain ⟨y,hy⟩ : ∃ y : P.rest, polar Q x.val y.val ≠ 0 := by
      by_contra! hn
      exact hx (ht.nondeg.1 x hn)
    refine ⟨x,(-t / polar Q x.val y.val) • y,?_⟩
    rw [Submodule.coe_smul,polar_smul_right,smul_eq_mul,div_mul_cancel₀ _ hy,neg_neg]
  · intro c
    refine ⟨slide P hq hd c,?_,slide_partner P hq hd c,fun w => ?_⟩
    · simp [slide_apply,polar_self,P.left,((P.mem_rest _).mp c.property).1]
    simp [slide_apply,((P.mem_rest _).mp w.property).1]
  intro c
  let R : Plane Q := ⟨P.v,P.u,P.right,P.left,(polar_comm Q _ _).trans P.dual⟩
  have hc : c.val ∈ R.rest := (R.mem_rest _).mpr ((P.mem_rest _).mp c.property).symm
  exact ⟨_,slide_partner R hq hd ⟨c.val,hc⟩⟩

end GI.LogSquared.Classical.Polar
