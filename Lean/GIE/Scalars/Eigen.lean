module

public import GIE.Scalars.Orbit

@[expose] public section

/-! # The period bound for a scalar detected by an additive character -/

noncomputable section
namespace GIE.Scalars

open GI GI.FiniteAlgebra Equiv
variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable {p b : ℕ} [Fact p.Prime]

variable {I E : Type} [Field E]

namespace Record

variable (d : Record K G I) (f : G → E) (c : E)
  (add : ∀ x y, f (x*y) = f x + f y) (eqn : ∀ x, f (d.σ x) = c*f x)

include eqn in
theorem raised (j : ℕ) (x : G) : f ((d.σ^j) x) = c^j * f x := by
  induction j with
  | zero => rw [pow_zero,pow_zero,one_mul]; rfl
  | succ j ih => rw [pow_succ',MulAut.mul_apply,eqn,ih,pow_succ',mul_assoc]

include add in
theorem at_identity : f 1 = 0 := by
  have h := add 1 1
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

include add eqn

theorem change_value (j : ℕ) (g : G) : f (d.changeBy j g) = (c^j-1)*f g := by
  have h := add g g⁻¹
  rw [mul_inv_cancel,at_identity f add] at h
  rw [changeBy,add,d.raised _ _ eqn,eq_neg_of_add_eq_zero_right h.symm,sub_mul,one_mul,sub_eq_add_neg]

variable [Fintype I]

theorem lower (n : ℕ) (x : G) (hx : d.δ x ∈ level d.a (n+1)) (nz : f x ≠ 0)
    (h : ∀ j : ℕ, 0 < j → j ≤ Fintype.card I → c^j ≠ 1) :
    ∃ y, d.δ y ∈ level d.a n ∧ f y ≠ 0 := by
  have step (m : ℕ) (hm : m ≤ Fintype.card I) :
      ∃ (y : G) (v : I → K), v ∈ level d.a (n+1) ∧ d.δ y - v ∈ level d.a n ∧
        f y ≠ 0 ∧ zeroThrough d.s m v := by
    induction m with
    | zero => exact ⟨x,d.δ x,hx,by simp,nz,fun _ j a b => by omega⟩
    | succ j ih =>
      obtain ⟨y,v,hv,e,ne,z⟩ := ih (by omega)
      refine ⟨d.changeBy (j+1) y,_,(level d.a _).sub_mem (d.turns _ (j+1) hv) hv,
        d.congr _ _ hv e,?_,advance z⟩
      rw [d.change_value _ _ add eqn]
      exact mul_ne_zero (sub_ne_zero.mpr (h _ (Nat.succ_pos _) hm)) ne
  obtain ⟨y,v,_,e,ne,z⟩ := step (Fintype.card I) le_rfl
  rw [vanish z,sub_zero] at e
  exact ⟨y,e,ne⟩

theorem period_bound [Finite K] (primary : IsPGroup p G) (div : p ∣ Nat.card K)
    (nz : ∃ x, f x ≠ 0) :
    ∃ j : ℕ, 0 < j ∧ j ≤ Fintype.card I ∧ c^j = 1 := by
  by_contra! h
  have van (n : ℕ) (x : G) (hx : d.δ x ∈ level d.a n) : f x = 0 := by
    induction n generalizing x with
    | zero =>
      rw [d.inject _ ((Submodule.mem_bot ..).mp hx)]
      exact at_identity f add
    | succ n ih =>
      by_contra ne
      obtain ⟨y,hy,b⟩ := d.lower _ _ add eqn n x hx ne h
      exact b (ih y hy)
  obtain ⟨n,hn⟩ := exhaust d.a primary div
  obtain ⟨x,hx⟩ := nz
  exact hx (van n x (hn.symm ▸ Submodule.mem_top))

end Record

end GIE.Scalars
