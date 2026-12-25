module

public import GIReduce.LogSquared.Positions.TreePassiveRoundImageTotal

@[expose] public section

/-!
# A single enumeration allowance for the entire list of retained factors
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    (omitSet : Finset (Index P))
open Subgroup

variable {I : Type} [Fintype I] (A : Named G I) (t : ℕ)
    [Finite G] [∀ i, Finite (A.E i)] (main : CFSG)
    (h : Gap A ⊤ t) {r : ℕ} (hw : ∀ i, A.width i ≤ r)

open GI.LogSquared.Models
variable [∀ i, DecidableEq (simpleType P i)] (tables : ∀ i, CoverTable (simpleType P i))
    (b : ℕ)

open GI.Service
variable (c : CoverFacts) {p k : ℕ}
    (models : ∀ j : Survivors P tables b r, NaturalCover (simpleType P j.val)
      p (pickedWidth P tables b j)) {X : Type} [Fintype X]
    [DecidableEq X] [DecidableEq G] (D : Domain G X)
    [DecidableEq (Survivors P tables b r)] [Fintype (Survivors P tables b r)]
    (s : List (retained q P (discarded P tables b r))) (hs : listGroup s = ⊤)
    (hk : 1 ≤ k)
    (polar : ∀ j : Survivors P tables b r, ∀ M, (pickedModel P tables b j).2 = .quad M →
      Nat.card (imageRead (remainder q P (discarded P tables b r)) (Fintype.card X^2) j).ker ≤
        Nat.card (models j).field ^ ((models j).dimension*k))
local notation "π₀" => remainder q P (discarded P tables b r)
local notation "B₀" => retained q P (discarded P tables b r)
local notation "depthX" => Fintype.card X^2
local notation "tabs₀" => (fun j : Survivors P tables b r => tables (Subtype.val j))
local notation "onto₀" => remainder_onto q hq P (discarded P tables b r)
local notation "kernel₀" => (fun j : Survivors P tables b r =>
  picked_kernel q hq P main tables b c models (D.restrict B₀) hk j (polar j))
attribute [local instance] jointDefect_normal

def tableAllowance (d r k : ℕ) := max (max 32 (d^2)) (2^(r^2*(64*k+1)))

include h hw hq polar hk main c in
theorem selected_work [Finite Q] [Group.IsSolvable q.ker] (hr : RadicalFree Q) :
    (∑ j : Survivors P tables b r, imageCharge π₀ (D.restrict B₀) s hs tabs₀ k j) ≤
      tableAllowance (Fintype.card X) r k ^ 10 := by
  apply image_total π₀ (D.restrict B₀) s hs tabs₀ onto₀ models kernel₀
    (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))
  intro j
  apply le_trans _ (le_max_right _ _)
  change (tables j.val).rows.length ^ (64*k+1) ≤ _
  rw [(tables j.val).length,pow_mul 2 (r^2)]
  exact Nat.pow_le_pow_left (simple_order q hq P A t h hw hr j.val) _

end Passive

end Mixed
end GI.LogSquared.Positions
end

