module

public import GIReduce.Vector.Affine.Digit.Line
public import GIReduce.Vector.Affine.Digit.Choice

@[expose] public section

/-!
# The affine instance on the selected line

The first invocation yields generators of the full vector stabilizer.
Subsequent invocations inside the computed digit subgroup test one
marking of a coset. All invocations use the same scalar action.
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

def stabList : List T.S :=
  (N.domain.restrict T.S).reduce
    (Sift.stabilizerList T.outer z.i (asMembers T.S T.gens rfl))

theorem stabList_exact : listGroup z.stabList = z.L := by
  rw [stabList,Service.Domain.reduce_eq,Sift.stabilizerList_correct,asMembers_generated,top_inf_eq]

def domain := (N.domain.restrict T.S).restrict z.L

def frame : Dispatch.Frame p P where
  G := z.L
  V := z.Line
  π := z.domain.ρ
  faithful := z.domain.faithful
  points := z.domain.points
  full := z.domain.covers
  gens := asMembers z.L z.stabList z.stabList_exact
  generated := asMembers_generated _ _ _
  action := z.scalar
  coords := C.child.lineData z.x
  solvable := by
    have := z.cyclic
    exact Group.isSolvable_of_comm (isMulCommutative_iff.mp IsCyclic.isMulCommutative)

theorem dimension : z.frame.dimension ≤ N.dimension := by
  rw [Dispatch.Frame.dimension_eq]
  refine le_trans ?_ C.smaller
  rw [C.child.dimension_eq]
  exact Submodule.finrank_le _

def source : z.Line := ⟨z.x,C.child.action.mem_line _ _⟩

def equation (y : z.Line) : Dispatch.Affine z.frame where
  f g := z.scalar.act g z.source - z.source
  cocycle g h := by
    change z.scalar.act (g*h) z.source - z.source =
      z.scalar.act h (z.scalar.act g z.source - z.source) + (z.scalar.act h z.source - z.source)
    erw [z.scalar.act_mul,map_sub,sub_add_sub_cancel]
  target := y - z.source

theorem equation_iff (y : z.Line) (g : z.L) :
    g ∈ (z.equation y).solutions ↔ C.child.action.act (z.route g) z.x = y.val := by
  change z.scalar.act g z.source - z.source = y - z.source ↔ _
  rw [sub_left_inj]
  exact Subtype.ext_iff

def kernelRun := (z.equation z.source).solve (Dispatch.effective p P)

theorem kernel_correct :
    answers z.kernelRun.answer = RightSet z.scalar.left.ker (1 : z.L) := by
  erw [z.kernelRun.correct]
  ext g
  erw [z.equation_iff,mem_rightSet,inv_one,mul_one,MonoidHom.mem_ker,z.kernel]
  rfl

def kernelList : List z.L := z.domain.reduce ((z.kernelRun.answer.map GeneratorCoset.generators).getD [])

theorem kernelList_exact : listGroup z.kernelList = z.scalar.left.ker := by
  have h := z.kernel_correct
  erw [kernelList,Service.Domain.reduce_eq]
  cases e : z.kernelRun.answer with
  | none =>
    rw [e] at h
    exact False.elim (show (1 : z.L) ∈ answers (none : Option (GeneratorCoset z.L)) from
      h.ge (mem_rightSet_self _ _))
  | some b =>
    rw [e] at h
    exact ((rightSet_eq_iff _ _ b.rep (1 : z.L)).mp h).1

def digit : Digit.Cut z.scalar.left d :=
  let _ := z.cyclic
  Digit.choose z.domain z.scalar.left z.frame.gens z.kernelList z.frame.generated z.kernelList_exact
    z.bounded

theorem kernel_bound : z.kernelRun.work ≤ (N.dimension+1)^30 :=
  ((z.equation z.source).solve_work _).trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ z.dimension) _)

end Problem.Violation
end Restriction
end GI.Vector.Affine.Frame
