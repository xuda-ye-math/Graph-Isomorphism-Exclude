module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Probe.Input

@[expose] public section

/-!
# Recovering the full joint kernel from a regular probe

The probe answers a stabilizer question, so any exact coset returned
has the required subgroup. Including its generators back in the old
cover yields the denominator. Clip after projecting to keep a uniform
bound on arbitrary replies.
-/

namespace GI.Vector.Homogeneous.Relative

noncomputable section

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Abelian.Types Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

variable (a : A.probeFrame.Raw)

def probeRows : List A.output.ker := (a.map GeneratorCoset.generators).getD []

theorem probeRows_exact (ha : A.probePair.Good a) :
    listGroup (A.probeRows a) = A.probeAction.left.ker := by
  have he : answers a = RightSet A.probeAction.left.ker (1 : A.output.ker) := by
    refine ha.1.trans ((Regular.lifted_exact A.probeAction).trans ?_)
    ext g
    rw [mem_rightSet,inv_one,mul_one]
    rfl
  cases a with
  | none => exact False.elim (Set.notMem_empty _ (he.ge (mem_rightSet_self _ _)))
  | some b => exact ((rightSet_eq_iff _ _ _ _).mp he).1

def probeLift := (A.probeRows a).map A.output.ker.subtype

theorem probeLift_exact (ha : A.probePair.Good a) :
    listGroup (A.probeLift a) = A.denote.ker := by
  rw [probeLift,listGroup_map,A.probeRows_exact a ha,A.probe_project]

theorem probeLift_short (ha : A.probePair.Good a) :
    (A.probeLift a).length ≤ Nat.card P * Nat.card P := by
  rw [probeLift,List.length_map]
  cases a with
  | none => exact Nat.zero_le _
  | some b => exact ha.2 b rfl

variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq P]
    (S : Split.System A.linear A.top.ker I) (o : I)
    (b : (A.child S o).probeFrame.Raw)

def probeRelations : A.Relations S o :=
  A.clipRelations S o ((A.child S o).probeLift b)

theorem probeRelations_good (hb : (A.child S o).probePair.Good b) :
    Relative.Relations.Good A S o (A.probeRelations S o b) := by
  rw [Relations.Good,probeRelations,A.clipRelations_eq S o _
    ((A.child S o).probeLift_short b hb)]
  exact (A.child S o).probeLift_exact b hb

end

end GI.Vector.Homogeneous.Relative
