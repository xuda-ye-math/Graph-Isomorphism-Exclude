module

public import GIReduce.LogSquared.Positions.TreeDualImageFinish
public import GIReduce.LogSquared.Positions.TreePassiveTerminal

@[expose] public section

/-!
# Generate the active kernel and collect the corrected answer from its translates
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
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service GI.LogSquared.Coordinates
open Module Function
variable {p d M : ℕ} [Fact p.Prime] {G α : Type} [Group G]
    (j : Cyclic (ZMod p) G d α) {I : Type} [Fintype I]
    {T : I → Type} [∀ i, Group (T i)] (f : ∀ i, j.H →* T i)

abbrev translates := branchReply j.task j.x j.y (terminalGroup f)

structure Scan (M : ℕ) where
  seeds : Seeds (terminalGroup f)
  plan : Query (translates j f) (Corrected j.task j.x j.y)
  bound : ∀ reply, (plan.requests reply).length ≤ 2^M

variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq j.H]
    (D : Domain j.H X) [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (b : I → ℕ) (hb : ∀ i, Nat.card (T i) ≤ 2^b i) (hm : ∑ i, b i ≤ M)

local notation "s₀" => j.seeds.entries
local notation "h₀" => j.seeds.top

def scanSeeds : Seeds (terminalGroup f) where
  entries := leafList f D s₀ h₀ b hb
  top := (leafList_spec f D s₀ h₀ b hb).1
  short := by
    let _ := Finite.of_injective _ D.faithful
    rw [leafList,fullList,liftList_length]
    have h := compressWith_order D.member_iff
      (smallGenerators _ _ (terminalTest_iff f) s₀ (leafCap b))
    have he := (leaf_output f D s₀ h₀ b hb).1.generated
    rw [← he]
    exact h

include hm in
def scanActive : Scan j f M := by
  classical
  let a := Module.finBasis j.F j.C
  let e := Module.finBasis (ZMod p) j.F
  let v := Module.finBasis j.F j.V
  exact ⟨scanSeeds j f D b hb,terminal f D s₀ h₀ b hb j.task a j.x j.y e v,
    terminal_count f D s₀ h₀ b hb j.task a j.x j.y e v hm⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

