module

public import GIReduce.Vector.Affine.Induced.Match
public import GIReduce.Vector.Affine.Digit.Run

@[expose] public section

/-!
# Exact vector transport from the induced projective coset

A complete projective answer provides both invariants for the scalar
restart procedure. The witness is removed before that procedure and
multiplied back into the final complete answer.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace Chain

open GI.FiniteAlgebra.Transport Equiv

variable {a R : ℕ} [DecidableEq P] (C : N.Chain a R)

variable (v w : N.V) (b : GeneratorCoset N.G) (h : b.solutions = C.projective v w)

include h in
theorem normalize (g : N.G) (hg : g ∈ listGroup b.generators) :
    C.last.agree (N.action.act g v) (N.action.act b.rep⁻¹ w) := by
  have hi : C.last.agree (N.action.act (g*b.rep) v) w :=
    h.le ((mul_mem_rightSet _ _ _).mpr hg)
  have he := Restriction.agree_move hi b.rep⁻¹
  rw [← N.action.act_mul,mul_inv_cancel_right] at he
  exact he

include h in
theorem goal : C.last.agree (N.action.act b.rep⁻¹ w) v := by
  have he := C.normalize v w b h 1 (Subgroup.one_mem _)
  rw [N.action.act_one] at he
  exact fun i => (he i).symm

def residual : C.last.Problem v where
  gens := N.domain.reduce b.generators
  target := N.action.act b.rep⁻¹ w
  stable := by
    rw [Service.Domain.reduce_eq]
    exact fun g hg i => (C.normalize v w b h g hg i).trans (C.goal v w b h i)
  compatible := C.goal v w b h

theorem recovery :
    (fun g => g*b.rep) '' (C.residual v w b h).solutions = {g | N.action.act g v = w} := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    change N.action.vectors.act v (g*b.rep) = w
    rw [RightAction.act_mul,N.action.vectors.act_eq_iff]
    exact hg.2.symm
  · intro hx
    have hp : x ∈ C.projective v w := fun i =>
      congrArg (fun y => C.last.child.action.annihilator (C.last.row y i)) hx
    refine ⟨x*b.rep⁻¹,⟨?_,?_⟩,inv_mul_cancel_right _ _⟩
    · exact (N.domain.reduce_eq _).ge (h.ge hp)
    · rw [N.action.act_mul,show N.action.act x v = w from hx]
      rfl

variable (E : Short.Engine) (hs : N.action.Simple)

def adjust (q : Option (GeneratorCoset N.G)) (hq : answers q = C.projective v w) :
    LinearAnswer N v w :=
  match q with
  | none =>
    ⟨none,by
      symm
      apply Set.eq_empty_of_forall_notMem
      intro g hg
      exact hq.ge (show g ∈ C.projective v w from fun i =>
        congrArg (fun y => C.last.child.action.annihilator (C.last.row y i)) hg),0⟩
  | some z =>
    let y := (C.residual v w z hq).run E hs
    ⟨Dispatch.Result.shift (MonoidHom.id _) z.rep y.answer,by
      rw [Dispatch.Result.shift_exact,y.exact]
      exact C.recovery v w z hq,y.work⟩

def finish : LinearAnswer N v w :=
  let z := C.transport v w E
  let y := C.adjust v w E hs z.1 (C.transport_exact v w E)
  ⟨y.answer,y.exact,C.total v w + z.2 + y.charge⟩

end Chain
end GI.Vector.Affine.Frame
