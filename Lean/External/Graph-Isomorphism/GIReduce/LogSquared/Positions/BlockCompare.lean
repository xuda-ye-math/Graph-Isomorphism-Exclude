module

public import GIReduce.LogSquared.Positions.BlockMerge
public import GIReduce.LogSquared.Positions.TreeLayerRecord

@[expose] public section

/-!
# One semisimple comparison with all ordered requests materialized before intersection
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

include hs hl hp hk hτ in
def compare (next : Solve D s P l π τ ρ x y) :
    Stack.Reply (hits D π ρ x y) := by
  let _ : Finite L := Finite.of_injective _ U.faithful
  let M := cache D s P l π τ ρ x y hτ next
  exact merge D s P l π ρ x y M hs hl
    (cache_exact D s P l π τ ρ x y hτ next) hp ks τ hk hτ f U

omit [DecidableEq L] in
theorem total_meets (M : Table I H L) :
    (s.flatMap (fun u => (branch D P l M ks τ u).requests f)).length ≤ s.length*l.length := by
  induction s with
  | nil => simp
  | cons u s ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (branch_count D P l M ks τ f u)

omit [DecidableEq L] in
theorem cached_dimensions {b m : ℕ} (hb : Periods H b)
    (hr : ∀ i ∈ l, P.left i ≤ P.width i) (hd : (l.map P.size).sum ≤ m)
    (M : Table I H L) (hm : Exact D s P l π ρ x y M) :
    squares (dimensions P (M.map Prod.fst)) ≤ b*m^2 ∧
    ∀ n ∈ dimensions P (M.map Prod.fst), n ≤ m := by
  rw [hm.1]
  exact executed D s P l hb hr hd (List.Sublist.refl _)

end Blocks

end Mixed
end GI.LogSquared.Positions
end

