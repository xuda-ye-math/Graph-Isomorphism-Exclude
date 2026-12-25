module

public import GIReduce.LogSquared.Positions.TreeDualImageWire
public import GIReduce.LogSquared.Positions.TreePassiveGuard

@[expose] public section

/-!
# Package the positive requests with the returned representative and correcting unit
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
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service Function
variable {G H L X Y Z : Type} [Group G] [Group H] [Group L]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [DecidableEq G] [DecidableEq H] [DecidableEq L]
    (U : Domain G X) (D : Domain H Y) (E : Domain L Z)
    (f : G →* H) (η : L →* H) (he : Surjective η) (u : Seeds L)
    {p : ℕ} [Fact p.Prime]
    {C F V S : Type} [Group S] [Ring C] [Field F] [Algebra F C]
    [AddCommGroup V] [Module F V] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (A : Context F S V C) (v w : V) [Algebra (ZMod p) F] [DecidableEq F]
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq S] (domain : Domain S Ω)
    (roots : List S) (ht : listGroup roots = ⊤) {k m n : ℕ}
    (a : Basis (Fin m) F C) (b : Basis (Fin k) (ZMod p) F) (c : Basis (Fin n) F V)

structure Round (p : ℕ) [Fact p.Prime] (L : Type) [Group L] (α : Type) (budget : ℕ) where
  index : Type
  answer : index → Type
  dim : index → ℕ
  positive : ∀ i, 0 < dim i
  task : ∀ i, Cyclic (ZMod p) L (dim i) (answer i)
  program : Query answer α
  bound : ∀ r, ((program.requests r).map dim).sum ≤ budget

include he ht in
def codedRound {budget : ℕ} (z : Cut.Plan (codeReply f p) (codeCost f p)
    (mixedSet A.action C v w) budget) :
    Round p L (Corrected A v w) budget where
  index := Code f p
  answer := codeReply f p
  dim := codeCost f p
  positive := codeCost_pos f p
  task i := imageJob U D E f η he u i.2
  program := checked A a v w domain roots ht b c z.program
  bound r := by
    rw [checked_requests]
    split
    · exact Nat.zero_le _
    · exact z.bound r

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

