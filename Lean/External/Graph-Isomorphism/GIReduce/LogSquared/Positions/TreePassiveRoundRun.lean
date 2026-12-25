module

public import GIReduce.LogSquared.Positions.TreePassiveRoundGaps

@[expose] public section

/-!
# Execute the fixed-depth recursion and the last solvable comparison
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

def finalRound : RoundSolver R C t W 8 := by
  intro Y _ _ z v hs U _ _
  let _ : Group.IsSolvable v.envelope.image := hs
  exact fun _ => v.finish v.envelope v.start U

variable (main : CFSG) (ht : 0 < t) (build : Engine R C)

def beforeRound (go : RoundSolver R C t W (j+1)) : RoundSolver R C t W j := by
  intro Y _ _ z v hs _ code h _
  let _ : Group.IsSolvable v.envelope.image := hs
  let inputs : Inputs p Y z v.envelope := roundInputs main ht go v.envelope build
  exact (frameRun main inputs v v.start (fun hp => ⟨code hp,⟨h⟩⟩)).log.value

def rounds : ∀ (k j : ℕ), j+k = 8 → RoundSolver R C t W j
  | 0, j, hj => by
      have he : j = 8 := by omega
      subst j
      exact finalRound
  | k+1, j, hj => beforeRound main ht build (rounds k (j+1) (by omega))

def eight : RoundSolver R C t W 0 := rounds main ht build 8 0 rfl

end Passive

end Mixed
end GI.LogSquared.Positions
end

