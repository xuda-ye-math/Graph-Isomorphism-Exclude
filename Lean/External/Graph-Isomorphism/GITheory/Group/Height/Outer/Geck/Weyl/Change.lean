module

public import GITheory.Group.Height.Outer.Geck.Line.Independent

@[expose] public section

/-!
# Change of root frame

The root coefficient is linear under a change of frame, including in
small characteristic. Lift the frames together and specialize the scalar
from characteristic zero using the pivot of the element at one.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] {j : ι}

namespace Frame

theorem change_zero [CharZero K] (C D : Frame b K j) :
    ∃ r : K, ∀ a, C.element a = D.element (r * a) := by
  obtain ⟨r,he⟩ := adjoint_line j D.generator_mem D.generator_degree D.generator_ne
    C.generator_mem C.generator_degree
  refine ⟨r,fun a => matrix_injective ?_⟩
  rw [element_exp,element_exp,he,smul_smul,mul_comm]

theorem change_element (C D : Frame b K j) (a : K) :
    C.element a = D.element (D.read (C.element 1) * a) := by
  obtain ⟨L,_,_,⟨t⟩⟩ := Specialization.exists_lift K
  obtain ⟨C',hc⟩ := exists_lift t C
  obtain ⟨D',hd⟩ := exists_lift t D
  obtain ⟨r,he⟩ := change_zero C' D'
  have hr := hd.read (hc.element t.one)
  rw [he,mul_one,read_element] at hr
  obtain ⟨x,hx⟩ := t.onto a
  have hp := hc.element hx
  rw [he] at hp
  exact hp.unique (hd.element (t.mul hr hx))

theorem change_ne (C D : Frame b K j) : D.read (C.element 1) ≠ 0 := by
  intro he
  have hh := C.change_element D 1
  rw [he,zero_mul,D.element_zero,← C.element_zero] at hh
  exact one_ne_zero (C.element_injective hh)

theorem change_scalar (C D : Frame b K j) :
    ∃ r : K, r ≠ 0 ∧ ∀ a, C.element a = D.element (r * a) :=
  ⟨_,C.change_ne D,C.change_element D⟩

end Frame
end GI.Geck.Bruhat
end
