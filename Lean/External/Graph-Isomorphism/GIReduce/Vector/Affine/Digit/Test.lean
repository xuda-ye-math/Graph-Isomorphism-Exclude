module

public import GIReduce.Vector.Affine.Digit.Marks

@[expose] public section

/-!
# Computing one mark

Pull back the target by a single route. Equality of annihilators
makes this a point in the chosen line, so the test is one affine
transport with cyclic linear image.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace Restriction

open GI.FiniteAlgebra.Transport

variable [DecidableEq P] {C : N.Restriction} {v : N.V}

namespace Problem.Violation

variable {T : C.Problem v} (z : T.Violation)

variable (w : N.V) (hw : C.agree w v) (g : T.S)

def endpoint : z.Line :=
  ⟨C.child.action.act (C.route z.i g.val)⁻¹ (C.row w (T.outer.act z.i g)),by
    apply C.child.action.ann_le_line _ C.simple z.nonzero
    rw [← C.child.action.move_annihilator,hw,← T.stable_at g z.i,
      ← C.child.action.move_annihilator,C.child.action.adjoint.subspaces.act_inv]⟩

def test := ((z.equation (z.endpoint w hw g)).restrict z.digit.gens 1).solve
  (Dispatch.effective p P)

theorem test_bound : (z.test w hw g).work ≤ (N.dimension+1)^30 :=
  (((z.equation _).restrict _ _).solve_work _).trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ z.dimension) _)

theorem hit_iff (b : listGroup z.digit.gens) :
    b ∈ ((z.equation (z.endpoint w hw g)).restrict z.digit.gens 1).solutions ↔
      z.hits w (b.val.val*g) := by
  erw [Dispatch.Affine.restrict_exact,Set.mem_ofPred_eq,mul_one,z.equation_iff]
  rw [hits,Subgroup.coe_mul,T.outer.act_mul,show T.outer.act z.i b.val.val = z.i from b.val.property,
    C.route_mul,z.fixed,C.child.action.act_mul]
  exact ((C.child.action.vectors.act_eq_iff _ _ _).trans eq_comm).symm

theorem test_iff : (z.test w hw g).answer.isSome ↔ z.marked w g := by
  have h := (z.test w hw g).correct
  have e : (z.test w hw g).answer.isSome ↔ (answers (z.test w hw g).answer).Nonempty := by
    cases (z.test w hw g).answer with
    | none => exact iff_of_false (by simp) (fun ⟨_,h⟩ => h)
    | some b => exact iff_of_true rfl ⟨_,mem_rightSet_self _ _⟩
  rw [e,h]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b.val.val,⟨_,b.property,rfl⟩,(z.hit_iff w hw g b).mp hb⟩
  · rintro ⟨a,⟨b,hb,rfl⟩,ha⟩
    exact ⟨⟨_,hb⟩,(z.hit_iff w hw g ⟨b,hb⟩).mpr ha⟩

end Problem.Violation
end Restriction
end GI.Vector.Affine.Frame
