module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Basic

@[expose] public section

/-!
# Compressing a one-block operand in the original faithful action

The first base coordinate recovers every generator on one block with a
zero-degree auxiliary group. Lifting the compressed generators back keeps
the block type and auxiliary presentation unchanged, so a reply needs no
conversion. Other operands pass through unchanged.
-/

namespace GI.Vector.Homogeneous.Terminal.Compress

open GI.Faithful GI.Tables

variable {G L α : Type} [Group G] [Group L] {k s d n W : ℕ} {μ : G →* L} {r : Rates}

variable (R : Numbered k s G) (w : Tables.Question k G)

def extract (z : w.problem.Source) := (z.base ⟨0,w.problem.positive⟩).1

def diagonal : G →* w.problem.Source where
  toFun x := ⟨fun _ => (x,1),1⟩
  map_one' := rfl
  map_mul' _ _ :=
    Wreath.ext (funext fun _ => Prod.ext rfl (one_mul _).symm) (one_mul _).symm

theorem inverse (h : w.problem.q = 1 ∧ w.extra.degree = 0) :
    Function.LeftInverse (diagonal w) (extract w) := by
  have q : Subsingleton (Fin w.problem.q) := by rw [h.1]; infer_instance
  have a : Subsingleton (Perm w.extra.degree) := by rw [h.2]; infer_instance
  intro z
  apply Wreath.ext
  · funext i
    apply Prod.ext
    · exact congrArg (fun j => (z.base j).1) (Subsingleton.elim _ _)
    · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

def operand (z : GeneratorCoset w.problem.Source) : GeneratorCoset w.problem.Source :=
  if w.problem.q = 1 ∧ w.extra.degree = 0 then
    ⟨(Fibers.compress R (z.generators.map (extract w))).map (diagonal w),z.rep⟩
  else z

theorem operand_exact (z : GeneratorCoset w.problem.Source) :
    (operand R w z).solutions = z.solutions := by
  unfold operand
  split
  next h =>
    change RightSet (listGroup ((Fibers.compress R (z.generators.map (extract w))).map
      (diagonal w))) z.rep = _
    rw [listGroup_map,Fibers.compress_exact,← listGroup_map,List.map_map,
      (inverse w h).comp_eq_id,List.map_id]
    rfl
  · rfl

def question : Tables.Question k G where
  extra := w.extra
  problem := { w.problem with
    left := operand R w w.problem.left
    right := operand R w w.problem.right }

theorem projected_iff (z : w.Reply) :
    Projected s μ (question R w) z ↔ Projected s μ w z := by
  let u := projection μ w
  have h (a : GeneratorCoset w.problem.Source) :
      ((operand R w a).project u).solutions = (a.project u).solutions := by
    rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct,operand_exact]
  change ((GeneratorCoset.interpret z).solutions = u ⁻¹'
    (((operand R w w.problem.left).project u).solutions ∩
      ((operand R w w.problem.right).project u).solutions) ∧ _) ↔ _
  rw [h,h]
  rfl

end GI.Vector.Homogeneous.Terminal.Compress
