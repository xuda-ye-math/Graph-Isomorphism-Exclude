module

public import GIReduce.LogSquared.Positions.BlockSite

@[expose] public section

/-!
# All semisimple comparisons reduced to cyclic subproblems on their actual labels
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
variable (l : List I) {L X : Type} [Group L] (π : L →* H)
    (ρ : RightAction L X) (x y : I → X)

variable (hs : ∀ g, g ∈ s) (hl : ∀ i, i ∈ l)


open Coupling
variable (hp : Parameters D P π ρ x y) (ks : List L) (τ : H → L)
    (hk : listGroup ks = π.ker) (hτ : Function.RightInverse τ π)
    (f : ∀ q : Pair L, q.Reply)

variable {Y : Type} [Fintype Y] [DecidableEq Y] [DecidableEq L] (U : GI.Service.Domain L Y)

variable (a : ∀ q, Site D s P l π τ ρ x y q)

include hs hl hp hk hτ in
def semisimple (next : CyclicCalls D s P l π τ ρ x y a) : Stack.Reply (hits D π ρ x y) :=
  compare D s P l π ρ x y hs hl hp ks τ hk hτ f U
    (fromCyclic D s P l π τ ρ x y a next)

variable (k : Type) [Field k] [∀ i, Algebra k (D.K i)]
open Module

def requestDims := (calls D s P l).attach.map fun q =>
  finrank k (Stack.Rows (D.K q.val.1) (Fin (P.copies q.val.1) → D.K q.val.1)
    (P.left q.val.1))

omit [DecidableEq L] in
theorem request_dims (hd : ∀ i, P.degree i = finrank k (D.K i)) :
    requestDims D s P l k = schedule D s P l := by
  let dim : Request I H → ℕ := fun q =>
    finrank k (Stack.Rows (D.K q.1) (Fin (P.copies q.1) → D.K q.1) (P.left q.1))
  have he : dim = fun q => P.child q.1 := by
    funext q
    unfold dim Shape.child Stack.Rows
    rw [hd,← Module.finrank_mul_finrank k (D.K q.1),Module.finrank_linearMap,
      Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin]
    ring
  change ((calls D s P l).attach.map (fun q => dim q.val)) = _
  rw [List.attach_map_val,he]
  rfl

end Blocks

end Mixed
end GI.LogSquared.Positions
end

