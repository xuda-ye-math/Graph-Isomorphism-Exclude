module

public import GIReduce.LogSquared.Positions.TreePassiveRoundCalls

@[expose] public section

/-!
# Resolve strict gaps by product changes on the selected subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z z' : Limits}
    {t C W j : ℕ}
variable {R : Encoding p} [Fintype Y] [DecidableEq Y]

variable (main : CFSG) (ht : 0 < t) (go : RoundSolver R C t W (j+1))
    (E : Envelope Y) [Group.IsSolvable E.image]

def switchGap (v : Instance p Y z) (r : InRound t C W j v.P)
    (plans : ProductPlans R C v) (large : z.M < v.active) : GapSolver v E := by
  intro w hw he hi hg B
  have hs : Group.IsSolvable (perm w.q.incl).toPerm.range :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hi.2.2)
  have ha := w.silent_gap E hi hg
  exact (plans large w hw he hs ha B).answer main ht go w ha (hw.symm ▸ r)

def roundInputs (build : Engine R C) : Inputs p Y z E where
  State v := R v × PLift (InRound t C W j v.P)
  setup v _ hp s := (build v hp s.1).1
  boundary v hv hp s :=
    let b := build v hp s.1
    b.1.endpoints v E hv hp b.2.1 (fun _ => solvableTerminal p E)
      (switchGap main ht go E v s.2.down b.2.2.2)
  descend v _ hp s i hd hr h :=
    ⟨(build v hp s.1).2.2.1 i hd hr h,⟨s.2.down.drop i.1⟩⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

