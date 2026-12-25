module

public import GIReduce.LogSquared.Positions.BlockEntry

@[expose] public section

/-!
# Squared prime dimensions and intersection counts for a presented semisimple problem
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
open Coupling
variable (l : List I) {L : Type} [Group L] (ks : List L) (τ : H → L)
    (f : ∀ q : Pair L, q.Reply)

variable (k : Type) [Field k] [∀ i, Algebra k (D.K i)]
    (a : ArrayData D) (hs : s.Nodup) (hn : l.Nodup) (hl : ∀ i, i ∈ l)
    (hc : ∀ i, Embeds (a.left i))

open Module

include hn hl hc in
theorem block_price [Fintype I] {b : ℕ} (hb : Periods H b) :
    let ds := requestDims D s (a.profile k) l k
    squares ds ≤ b * (finrank k a.carrier)^2 ∧
      ∀ n ∈ ds, n ≤ finrank k a.carrier := by
  dsimp only
  rw [request_dims D s _ l k (fun _ => rfl)]
  exact executed D s _ l hb (fun i _ => a.rank k i (hc i))
    (a.dimension k l hn hl).le (List.Sublist.refl _)

include hs hn in
theorem meet_price [Finite I] [Finite H] (M : Table I H L) :
    (s.flatMap (fun u => (branch D P l M ks τ u).requests f)).length ≤
      Nat.card H * Nat.card I :=
  (total_meets D s P l ks τ f M).trans
    (Nat.mul_le_mul hs.length_le_natCard hn.length_le_natCard)

end Blocks

end Mixed
end GI.LogSquared.Positions
end

