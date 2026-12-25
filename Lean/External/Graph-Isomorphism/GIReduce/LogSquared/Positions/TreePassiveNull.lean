module

public import GIReduce.LogSquared.Positions.TreePassiveEnvelope

@[expose] public section

/-!
# A zero-dimensional input needs neither a setup nor recursive state
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree Discrepancy

open GI.Service
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

variable (v : Instance p Y z)

omit [Fintype Y] [DecidableEq Y] in
theorem Instance.trivialSpace (hz : v.d = 0) : Subsingleton v.q.V := by
  have ht := v.q.size.trans hz
  have _ : FiniteDimensional (ZMod p) v.q.F := Module.Finite.of_finite
  exact finrank_zero_iff.mp ((Nat.mul_eq_zero.mp ht).resolve_left
    (Nat.ne_of_gt (Module.finrank_pos (R := ZMod p) (M := v.q.F))))

open GI.Tables.Subset

def Instance.nullAnswer (hz : v.d = 0) : v.Certificate := by
  have ht := v.trivialSpace hz
  have he : mixedSet v.q.task.action v.q.C v.q.x v.q.y = Set.univ :=
    Set.eq_univ_of_forall fun g => ⟨1,show v.q.task.move g 1 v.q.x = v.q.y from ht.elim _ _⟩
  refine ⟨⟨whole v.q.seeds.entries,(whole_correct v.q.seeds.top).trans he.symm,?_⟩,
    1,fun _ _ => ht.elim _ _⟩
  intro c hc
  cases hc
  exact v.q.seeds.short

def Instance.nullRun (hz : v.d = 0) : Execution v where
  log := ⟨v.nullAnswer hz,[],0⟩
  visits _ he := False.elim (List.not_mem_nil he)
  paid _ := Nat.zero_le _

end Passive

end Mixed
end GI.LogSquared.Positions
end

