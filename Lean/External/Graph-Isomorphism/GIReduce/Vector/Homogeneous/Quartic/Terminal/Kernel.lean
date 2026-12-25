module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Probe

@[expose] public section

/-!
# The terminal generator lists

The probe returns its stabilizer in the preimage subgroup. Projecting
the generators back to the original presentation recovers exactly the
hidden subgroup. Compression gives a quadratic list bound independent
of the index or the order of that subgroup.
-/

namespace GI.Vector.Homogeneous.Relative.LiftList

open GI.Faithful GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables

variable {p d u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w t} {C : Split.Cyclic A.top.ker d u}

theorem hidden (A : Relative N u w t) (C : Split.Cyclic A.top.ker d u) :
    (read A C).ker.map (A.preimage C).subtype = A.denote.ker := by
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
  intro h
  exact ⟨⟨g,A.preimage_invisible C h⟩,MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp h)),rfl⟩

variable [DecidableEq P] (S : LiftList A C)

def probe := S.equation.solve (Dispatch.effective p P)

theorem probe_work : S.probe.work ≤ (N.width ^ 2 + 1)^30 :=
  (S.equation.solve_work _).trans (Nat.pow_le_pow_left (Nat.succ_le_succ S.dimension) _)

theorem probe_exact :
    answers S.probe.answer = RightSet (read A C).ker (1 : A.preimage C) := by
  refine S.probe.correct.trans (S.equation_exact.trans ?_)
  ext g
  rw [mem_rightSet,inv_one,mul_one]
  rfl

def output : List (A.preimage C) := (S.probe.answer.map GeneratorCoset.generators).getD []

theorem output_exact : listGroup S.output = (read A C).ker := by
  have h := S.probe_exact
  cases e : S.probe.answer with
  | none =>
    rw [e] at h
    exact False.elim (show (1 : A.preimage C) ∈
        answers (none : Option (GeneratorCoset (A.preimage C))) from h.ge (mem_rightSet_self _ _))
  | some b =>
    rw [e] at h
    rw [output,e]
    exact ((rightSet_eq_iff _ _ _ _).mp h).1

def relations : List N.G := N.domain.reduce (S.output.map (A.preimage C).subtype)

theorem relations_length : S.relations.length ≤ Fintype.card P ^ 2 :=
  N.domain.reduce_bound _

theorem relations_exact : listGroup S.relations = A.denote.ker := by
  rw [relations,N.domain.reduce_eq,listGroup_map,S.output_exact,hidden]

def terminal : Terminal.Hint d (presentation N) A.denote :=
  A.hint C S.gens S.relations S.generated S.relations_exact

theorem index : S.terminal.top.logIndex = Nat.clog 2 (A.cyclicGroup C).index :=
  A.hint_index C S.gens S.relations S.generated S.relations_exact

theorem order : Nat.card S.terminal.top.cover.denote = Nat.card A.G := S.terminal.order

end GI.Vector.Homogeneous.Relative.LiftList
