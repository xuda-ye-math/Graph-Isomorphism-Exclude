module

public import GIReduce.LogSquared.Positions.BlockRestore
public import GIReduce.LogSquared.Positions.BlockTrivial

@[expose] public section

/-!
# Store exactly one restored answer per scheduled request
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy FrameTree.Levels
variable {F H I : Type} [Field F] [Group H] (D : Centers F H I)
    [DecidableEq I] [∀ i j, DecidableEq (Iso D i j)] (s : List H)
variable (P : Shape I)
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable (l : List I) {L X : Type} [Group L] (π : L →* H) (τ : H → L)
    (ρ : RightAction L X) (x y : I → X) (hτ : Function.RightInverse τ π)

abbrev Key := {q // q ∈ calls D s P l}
abbrev Table (I H L : Type) [Group L] := List (Request I H × Option (GeneratorCoset L))

abbrev Solve := ∀ q : Key D s P l,
  Stack.Reply (localSet D q.val.1 q.val.2.1 π τ ρ x y q.val.2.2)

variable [Finite L] (next : Solve D s P l π τ ρ x y)

include hτ in
def saved (q : Key D s P l) :
    Stack.Reply (arrowSet D q.val.1 q.val.2.1 π ρ x y q.val.2.2) :=
  restore D _ _ π τ ρ x y hτ _ (rep_hits D _ _ _ _
    ((calls_iff D s P l _ _ _).mp q.property).2.2.2) (next q)

include hτ in
def cache : Table I H L :=
  (calls D s P l).attach.map fun q =>
    (q.val,(saved D s P l π τ ρ x y hτ next q).answer)

theorem cache_keys :
    (cache D s P l π τ ρ x y hτ next).map Prod.fst = calls D s P l := by
  rw [cache,List.map_map]
  exact List.attach_map_subtype_val _

def Exact (M : Table I H L) :=
  M.map Prod.fst = calls D s P l ∧
  ∀ z ∈ M, answers z.2 = arrowSet D z.1.1 z.1.2.1 π ρ x y z.1.2.2 ∧
    BudgetTest.Short z.2

theorem cache_exact : Exact D s P l π ρ x y (cache D s P l π τ ρ x y hτ next) := by
  refine ⟨cache_keys _ _ _ _ _ _ _ _ _ _ _,?_⟩
  intro z hz
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hz
  exact ⟨(saved D s P l π τ ρ x y hτ next q).sound,(saved D s P l π τ ρ x y hτ next q).short⟩

end Blocks

end Mixed
end GI.LogSquared.Positions
end

