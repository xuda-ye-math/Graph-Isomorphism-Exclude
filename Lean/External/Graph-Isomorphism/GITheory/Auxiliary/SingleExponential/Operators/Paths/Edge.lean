module

public import GITheory.Auxiliary.SingleExponential.Components.Layer

@[expose] public section

/-!
# Identification across a full rectangle

A zero kernel on either side gives uniqueness even for singular
coefficients. Fullness on the opposite side makes each kernel a
two-sided ideal, and the nonzero rectangle rules out the whole ring.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

open GI.Auxiliary.Residue Components Endpoints Module

private theorem simple_kernel {F A W : Type} [Field F] [Ring A] [Algebra F A]
    [IsSimpleRing A] [AddCommGroup W] [Module F W] (f : A →ₗ[F] W) (one : f 1 ≠ 0)
    (left : ∀ a b, f b = 0 → f (a * b) = 0) (right : ∀ a b, f a = 0 → f (a * b) = 0) :
    Function.Injective f := by
  let J := TwoSidedIdeal.mk' {a : A | f a = 0} (map_zero _)
    (fun {a b} ha hb => (LinearMap.ker f).add_mem ha hb)
    (fun {a} ha => (LinearMap.ker f).neg_mem ha)
    (fun {a b} => left a b) (fun {a b} => right a b)
  have mem (a : A) : a ∈ J ↔ f a = 0 := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  intro a b h
  apply sub_eq_zero.mp
  by_contra hn
  exact one ((mem 1).mp (IsSimpleRing.one_mem_of_ne_zero_mem J hn
    ((mem _).mpr (by rw [map_sub,h,sub_self]))))

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    {P R : Family F G W} {x : W} {z : Address P R}
    (full : Full P R x) (nz : cut P R z x ≠ 0)

include full in
theorem across (b : Corner z.1) : ∃ a : Corner z.2, pre P R x z b = post P R x z a :=
  (mem_left P R x z b).mp (by rw [(full z).1]; trivial)

include full in
theorem back (a : Corner z.2) : ∃ b : Corner z.1, pre P R x z b = post P R x z a :=
  (mem_right P R x z a).mp (by rw [(full z).2]; trivial)

include full nz

theorem pre_injective [IsSemisimpleRing R.coeff] : Function.Injective (pre P R x z) := by
  apply simple_kernel
  · exact (left_cut P R x z).trans_ne nz
  · intro a b h
    change a.val.val * b.val.val * cut P R z x = 0
    rw [mul_assoc,show b.val.val * cut P R z x = 0 from h,mul_zero]
  intro a b h
  obtain ⟨c,hc⟩ := across (z := z) full b
  change a.val.val * b.val.val * cut P R z x = 0
  change b.val.val * cut P R z x = cut P R z x * c.val.val at hc
  rw [mul_assoc,hc,← mul_assoc,show a.val.val * cut P R z x = 0 from h,zero_mul]

theorem post_injective [IsSemisimpleRing P.coeff] : Function.Injective (post P R x z) := by
  apply simple_kernel
  · exact (right_cut P R x z).trans_ne nz
  · intro a b h
    obtain ⟨c,hc⟩ := back (z := z) full a
    change cut P R z x * (a.val.val * b.val.val) = 0
    change c.val.val * cut P R z x = cut P R z x * a.val.val at hc
    rw [← mul_assoc,← hc,mul_assoc,show cut P R z x * b.val.val = 0 from h,mul_zero]
  intro a b h
  change cut P R z x * (a.val.val * b.val.val) = 0
  rw [← mul_assoc,show cut P R z x * a.val.val = 0 from h,zero_mul]

variable [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff]

theorem exists_identification :
    ∃ f : Corner z.1 ≃ₐ[F] Corner z.2, ∀ b, pre P R x z b = post P R x z (f b) := by
  choose f hf using across (z := z) full
  choose g hg using back (z := z) full
  have l := pre_injective full nz
  have r := post_injective full nz
  let e : Corner z.1 ≃ₗ[F] Corner z.2 := {
    toFun := f
    invFun := g
    left_inv b := l ((hg (f b)).trans (hf b).symm)
    right_inv a := r ((hf (g a)).symm.trans (hg a))
    map_add' b c := r (by rw [← hf,map_add,map_add,hf,hf])
    map_smul' c b := r (by rw [RingHom.id_apply,← hf,map_smul,map_smul,hf]) }
  refine ⟨AlgEquiv.ofLinearEquiv e ?_ ?_,hf⟩
  · exact r ((hf 1).symm.trans ((left_cut P R x z).trans (right_cut P R x z).symm))
  intro b c
  apply r
  change post P R x z (f (b*c)) = _
  rw [← hf]
  change b.val.val * c.val.val * cut P R z x = cut P R z x * ((f b).val.val * (f c).val.val)
  have eq (a) : a.val.val * cut P R z x = cut P R z x * (f a).val.val := hf a
  rw [mul_assoc,eq c,← mul_assoc,eq b,mul_assoc]

def edge : Corner z.1 ≃ₐ[F] Corner z.2 := (exists_identification full nz).choose

theorem edge_apply (b : Corner z.1) :
    pre P R x z b = post P R x z (edge full nz b) :=
  (exists_identification full nz).choose_spec b

theorem edge_iff (b : Corner z.1) (a : Corner z.2) :
    b.val.val * cut P R z x = cut P R z x * a.val.val ↔ edge full nz b = a := by
  change pre P R x z b = post P R x z a ↔ _
  rw [edge_apply full nz,(post_injective full nz).eq_iff]

end GI.Auxiliary.SingleExponential.Operators.Paths
