module

public import GIReduce.LogSquared.Positions.TreeDualRootInput

@[expose] public section

/-!
# Cyclic comparison by complete frame descent and logarithmically many product changes
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.LogSquared.Models FrameTree
variable {p r d : ℕ} [Fact p.Prime] {Y α : Type} (A : RootFamily p r)
    (j : Cyclic (ZMod p) (Full A.T Y) d α)
    (hs : Group.IsSolvable (perm j.incl).toPerm.range)


open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable [Fintype Y] [DecidableEq Y] (K : PanelKit p) (hr : highThreshold ≤ r)

def RootFamily.below (Y : Type) [Fintype Y] [DecidableEq Y] :
    Down p r A.widthSum (r * A.widthSum / 2) Y :=
  iterateLevels K hr (t := threshold) le_rfl
    ((Nat.le_succ _).trans A.count) A.total (Nat.clog 2 r - 1) _

def RootFamily.run : Execution (A.input j) := by
  classical
  let _ : Fintype (Supported (emptyFamily p r)) := Fintype.ofFinite _
  let v := A.input j
  exact frameRun K.main
    (frameInputs (z := A.limits) (u := r * A.widthSum) K hr le_rfl (A.below K hr Y)
      (emptyFamily p r) v.envelope) v v.start (fun _ => A.initial j hs)

def RootFamily.answer : Corrected j.task j.x j.y := (A.run j hs K hr).log.value

def RootFamily.restore : α := j.restore (A.answer j hs K hr).result

theorem RootFamily.correct :
    let y := A.answer j hs K hr
    answers y.result.answer = mixedSet j.task.action j.C j.x j.y ∧
    BudgetTest.Short y.result.answer ∧
    (∀ g, y.result.answer = some g → j.task.move g.rep y.unit j.x = j.y) := by
  intro y
  exact ⟨y.result.sound,y.result.short,y.correct⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

