module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Uniform.Branch

@[expose] public section

/-!
# The uniform case of the displayed path comparison
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.UniformRAM

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

theorem visible (h : Given Γ a) (hb : Num Γ (fun i => 2 ^ (a i).s)) :
    SmallTable.Visible Γ (fun i => (a i).problem) := by
  constructor
  · exact h.degree
  · exact hb
  · dsimp only [Task.problem, scalarTableInput]
    exact (display h).size
  · exact h.labels
  · dsimp only [Task.problem, scalarTableInput]
    exact (display h).actionList (fun i => (a i).q.gens) h.labels
  dsimp only [SmallTable.Problem.Index, SmallTable.Problem.cell, Task.problem, scalarTableInput]
  intro β Δ f inc j k hj hk
  exact cellWord (a := fun i => a (f i)) (h.weaken inc) (hb.weaken inc) j k hj hk

theorem cutWord (h : Given Γ a) (hb : Num Γ (fun i => 2 ^ (a i).s)) :
    Word Γ (fun i => Solvable.reply (a i).q.u (a i).cut.answer) :=
  SmallTable.solver.physical (visible h hb)

def task {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (hf : q.full) (he : q.individual) (hp : q.goal ≠ Set.univ)
    (hu : StageUniform q hf he hp) : Task where
  p := p
  G := G
  X := X
  W := W
  q := q
  hf := hf
  he := he
  bad := hp
  same := hu

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.UniformRAM

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths

/-- The first discrepant pair gives a scalar table with a proper answer.
All entries are evaluated in the original faithful permutation action. -/
def uniform : UniformCase where
  run q hf he hp hu := (UniformRAM.task q hf he hp hu).cut
  physical q hf he hp hu h hb :=
    UniformRAM.cutWord (a := fun i => UniformRAM.task (q i) (hf i) (he i) (hp i) (hu i)) h hb

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths
