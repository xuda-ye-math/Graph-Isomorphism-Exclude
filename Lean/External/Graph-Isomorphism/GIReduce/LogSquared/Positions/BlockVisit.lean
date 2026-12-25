module

public import GIReduce.LogSquared.Positions.BlockArchive

@[expose] public section

/-!
# Collect the actual site replies before merging the arrow table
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
    (ρ : RightAction L X) (x y : I → X)

variable (hs : ∀ g, g ∈ s) (hl : ∀ i, i ∈ l)


open Coupling
variable (hp : Parameters D P π ρ x y) (ks : List L)
    (hk : listGroup ks = π.ker) (hτ : Function.RightInverse τ π)
    (f : ∀ q : Pair L, q.Reply)

variable {Y : Type} [Fintype Y] [DecidableEq Y] [DecidableEq L] (U : GI.Service.Domain L Y)

variable (a : ∀ q, Site D s P l π τ ρ x y q)

include hs hl hp hk hτ in
def visit : Query (SiteReply D s P l π τ ρ x y a) (Stack.Reply (hits D π ρ x y)) :=
  letI := Finite.of_injective _ U.faithful
  (Query.gather (storeReply D s P l π τ ρ x y a) id (calls D s P l).attach).bind fun r =>
    .done (merge D s P l π ρ x y _ hs hl (archive_exact D s P l π τ ρ x y hτ a r)
      hp ks τ hk hτ f U)

variable (service : CyclicCalls D s P l π τ ρ x y a)

theorem visited :
    (visit D s P l π τ ρ x y hs hl hp ks hk hτ f U a).requests service =
      (calls D s P l).attach := by
  simp only [visit,Query.requests_bind,Query.requests,Query.gather_requests,
    List.map_id,List.append_nil]

variable (k : Type) [Field k] [∀ i, Algebra k (D.K i)]
open Module

def keySize (q : Key D s P l) :=
  finrank k (Stack.Rows (D.K q.val.1) (Fin (P.copies q.val.1) → D.K q.val.1)
    (P.left q.val.1))

theorem visited_dims :
    ((visit D s P l π τ ρ x y hs hl hp ks hk hτ f U a).requests service).map
      (keySize D s P l k) = requestDims D s P l k := by
  rw [visited]
  rfl

end Blocks

end Mixed
end GI.LogSquared.Positions
end

