module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Matrix units for the split four-dimensional form

A determinant isometry fixing the identity preserves trace and adjugate.
For the images b and c of the two off-diagonal units one gets square
zero and bc + cb = 1, including in characteristic two. The two diagonal
units must therefore map to bc and cb in one of the two orders.
-/

namespace GI.Height.OuterBudget.Quad.Split

open Matrix

abbrev M (F : Type*) := Matrix (Fin 2) (Fin 2) F

variable {F : Type*} [Field F]

def upper (F : Type*) [Field F] : M F := !![0,1;0,0]
def lower (F : Type*) [Field F] : M F := !![0,0;1,0]

theorem complementary : upper F * lower F + lower F * upper F = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,lower]

theorem decompose (x : M F) :
    x = x 0 0 • (upper F * lower F) + x 0 1 • upper F +
      x 1 0 • lower F + x 1 1 • (lower F * upper F) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper,lower]

theorem det_add_one (x : M F) : (x+1).det = x.det + x.trace + 1 := by
  simp [trace_fin_two,det_fin_two]
  ring

theorem adjugate_eq (x : M F) : x.adjugate = x.trace • (1 : M F) - x := by
  rw [adjugate_fin_two,trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem diagonal_choice (x : M F) (hx : x.det = 0) (hy : (1-x).det = 0)
    (hu : (x+upper F).det = 0) (hv : (x+lower F).det = 0) :
    x = upper F * lower F ∨ x = lower F * upper F := by
  simp [det_fin_two,upper,lower] at hx hy hu hv
  have h₁ : x 0 1 = 0 := by linear_combination hx - hv
  have h₂ : x 1 0 = 0 := by linear_combination hx - hu
  have h₃ : x 0 0 + x 1 1 = 1 := by linear_combination hx - hy
  rw [h₁,zero_mul,sub_zero] at hx
  rcases mul_eq_zero.mp hx with h|h
  · have h' : x 1 1 = 1 := by rwa [h,zero_add] at h₃
    right
    conv_lhs => rw [decompose x]
    simp [h,h',h₁,h₂]
  have h' : x 0 0 = 1 := by rwa [h,add_zero] at h₃
  left
  conv_lhs => rw [decompose x]
  simp [h,h',h₁,h₂]

variable (g : M F ≃ₗ[F] M F) (hg : ∀ x, (g x).det = x.det) (h₁ : g 1 = 1)

include hg h₁

theorem map_trace (x : M F) : (g x).trace = x.trace := by
  have h := hg (x+1)
  rwa [map_add,h₁,det_add_one,det_add_one,hg,add_left_inj,add_right_inj] at h

theorem map_adjugate (x : M F) : g x.adjugate = (g x).adjugate := by
  rw [adjugate_eq,adjugate_eq,map_sub,map_smul,h₁,map_trace g hg h₁]

theorem map_squares {x : M F} (ht : x.trace = 0) :
    g x * g x = -(x.det • (1 : M F)) := by
  have h := Matrix.adjugate_mul (g x)
  rw [adjugate_eq,map_trace g hg h₁,ht,zero_smul,zero_sub,neg_mul,hg] at h
  exact (neg_eq_iff_eq_neg).mp h

theorem map_upper_sq : g (upper F) * g (upper F) = 0 := by
  rw [map_squares g hg h₁ (by simp [upper,trace_fin_two])]
  simp [upper,det_fin_two]

theorem map_lower_sq : g (lower F) * g (lower F) = 0 := by
  rw [map_squares g hg h₁ (by simp [lower,trace_fin_two])]
  simp [lower,det_fin_two]

theorem map_complementary : g (upper F) * g (lower F) + g (lower F) * g (upper F) = 1 := by
  have h := map_squares g hg h₁ (x := upper F + lower F) (by simp [upper,lower,trace_fin_two])
  have hd : (upper F + lower F).det = -1 := by simp [upper,lower,det_fin_two]
  rwa [map_add,add_mul,mul_add,mul_add,map_upper_sq g hg h₁,map_lower_sq g hg h₁,
    zero_add,add_zero,hd,neg_smul,one_smul,neg_neg] at h

theorem product_choice :
    g (upper F * lower F) = g (upper F) * g (lower F) ∨
    g (upper F * lower F) = g (lower F) * g (upper F) := by
  obtain ⟨x,hx⟩ := g.surjective (g (upper F) * g (lower F))
  have hu : (g (upper F)).det = 0 := by rw [hg]; simp [upper,det_fin_two]
  have hv : (g (lower F)).det = 0 := by rw [hg]; simp [lower,det_fin_two]
  have hc := map_complementary g hg h₁
  have hd : x.det = 0 := by rw [← hg,hx,det_mul,hu,zero_mul]
  have he : (1-x).det = 0 := by
    rw [← hg,map_sub,h₁,hx,← hc,add_sub_cancel_left,det_mul,hv,zero_mul]
  have hf : (x+upper F).det = 0 := by
    rw [← hg,map_add,hx,← mul_add_one,det_mul,hu,zero_mul]
  have hh : (x+lower F).det = 0 := by
    rw [← hg,map_add,hx,← add_one_mul,det_mul,hv,mul_zero]
  rcases diagonal_choice x hd he hf hh with rfl|rfl
  · exact Or.inl hx
  right
  have hw := congrArg g (complementary (F := F))
  rw [map_add,h₁,hx,add_comm] at hw
  exact add_left_cancel (hw.trans hc.symm)

end GI.Height.OuterBudget.Quad.Split
