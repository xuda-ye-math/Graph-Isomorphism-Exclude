module

public import GITheory.Group.Classification.Root

@[expose] public section

/-!
# The additive center in the small Ree matrices

We use the upper triangular convention of
[Bäärnhielm, §3, equation (3.3)](https://arxiv.org/pdf/1206.0411#page=4).
Writing the perturbation as seven single entries leaves just one
nonzero product. The resulting cross term uses characteristic three.
-/

namespace GI.Ree

open Matrix
variable {F : Type*} [Field F] (π : F ≃+* F)

abbrev Mat (F : Type*) := Matrix (Fin 7) (Fin 7) F

def perturb (x : F) : Mat F :=
  single 0 3 (-π x) + single 0 5 (-x) + single 0 6 (-(π x)^2) +
  single 1 4 (-π x) + single 1 6 x + single 2 5 (π x) + single 3 6 (-π x)

def gamma (x : F) : Mat F := 1 + perturb π x

theorem perturb_mul (x y : F) :
    perturb π x * perturb π y = single 0 6 (π x * π y) := by
  simp (disch := decide) only [perturb,add_mul,mul_add,single_mul_single_same,
    single_mul_single_of_ne,zero_add,add_zero,neg_mul_neg]

theorem gamma_injective : Function.Injective (gamma π) := by
  intro x y he
  have hc := congrArg (fun M : Mat F => M 1 6) he
  simpa [gamma,perturb,single_apply,one_apply] using hc

theorem gamma_zero : gamma π 0 = 1 := by simp [gamma,perturb]

variable [CharP F 3]

theorem gamma_add (x y : F) : gamma π (x+y) = gamma π x * gamma π y := by
  have h₃ : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have hh : -(π x + π y)^2 = -(π x)^2 + -(π y)^2 + π x * π y := by
    linear_combination -π x * π y * h₃
  simp only [gamma,add_mul,mul_add,one_mul,mul_one,perturb_mul]
  simp only [perturb,map_add,hh,neg_add,Matrix.single_add]
  abel

def center (x : F) : (Mat F)ˣ :=
  ⟨gamma π x,gamma π (-x),by rw [← gamma_add,add_neg_cancel,gamma_zero],
    by rw [← gamma_add,neg_add_cancel,gamma_zero]⟩

end GI.Ree
