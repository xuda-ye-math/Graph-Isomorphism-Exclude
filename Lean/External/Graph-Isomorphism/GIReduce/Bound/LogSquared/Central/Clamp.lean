module

public import GIReduce.Bound.LogSquared.Central.Scalar

@[expose] public section

/-!
# Scalar correction for an intermediate coset

A projected table of exact vector transporters may accept only part
of the projective transporter. Its upper inclusion suffices for
normalization. The lower inclusion makes the last test complete.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}


namespace Clamp
open GI.FiniteAlgebra.Transport
variable [DecidableEq P] (C : N.Chain a r)

variable (v w : N.V) (b : GeneratorCoset N.G) (h : b.solutions ⊆ C.projective v w)

include h in
theorem normalize (g : N.G) (hg : g ∈ listGroup b.generators) :
    C.last.agree (N.action.act g v) (N.action.act b.rep⁻¹ w) := by
  have hi : C.last.agree (N.action.act (g*b.rep) v) w :=
    h ((mul_mem_rightSet _ _ _).mpr hg)
  have he := Restriction.agree_move hi b.rep⁻¹
  rw [← N.action.act_mul,mul_inv_cancel_right] at he
  exact he

include h in
theorem goal : C.last.agree (N.action.act b.rep⁻¹ w) v := by
  have he := normalize C v w b h 1 (Subgroup.one_mem _)
  rw [N.action.act_one] at he
  exact fun i => (he i).symm

def residual : C.last.Problem v where
  gens := N.domain.reduce b.generators
  target := N.action.act b.rep⁻¹ w
  stable := by
    rw [Service.Domain.reduce_eq]
    exact fun g hg i => (normalize C v w b h g hg i).trans (goal C v w b h i)
  compatible := goal C v w b h

theorem recovery (lo : {g | N.action.act g v = w} ⊆ b.solutions) :
    (fun g => g*b.rep) '' (residual C v w b h).solutions = {g | N.action.act g v = w} := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    change N.action.vectors.act v (g*b.rep) = w
    rw [RightAction.act_mul,N.action.vectors.act_eq_iff]
    exact hg.2.symm
  · intro hx
    refine ⟨x*b.rep⁻¹,⟨?_,?_⟩,inv_mul_cancel_right _ _⟩
    · exact (N.domain.reduce_eq _).ge (lo hx)
    · rw [N.action.act_mul,show N.action.act x v = w from hx]
      rfl

variable (E : Short.Engine) (hs : N.action.Simple)

def adjust (q : Option (GeneratorCoset N.G)) (lo : {g | N.action.act g v = w} ⊆ answers q)
    (hq : answers q ⊆ C.projective v w) :
    LinearAnswer N v w :=
  match q with
  | none =>
    ⟨none,by
      symm
      apply Set.eq_empty_of_forall_notMem
      intro g hg
      exact lo hg,0⟩
  | some z =>
    let y := (residual C v w z hq).run E hs
    ⟨Dispatch.Result.shift (MonoidHom.id _) z.rep y.answer,by
      rw [Dispatch.Result.shift_exact,y.exact]
      exact recovery C v w z hq lo,y.work⟩

end Clamp
end GI.LogSquared.Central
