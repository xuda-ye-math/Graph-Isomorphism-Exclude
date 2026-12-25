module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSelectedPairs

@[expose] public section

/-!
# Both comparison projections and the primary kernel on the actual retained group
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
local notation "prod₀" => selectedProduct q hq P main tables b c models D s hs hk polar
local notation "red₀" => reduceAxes π₀ depthX

variable {Z : Type} [Group Z] {U : I → Type} [∀ i, Group (U i)]
    (σ : G →* Z) (f : ∀ i, G →* U i) (data : Labels A σ f)
    (hb : 512 ≤ b) [Group.IsSolvable q.ker] [Group.IsSolvable σ.range]
    [Fact p.Prime] [∀ i, CharP (A.E i) p]

include hw data hb in
theorem selected_bridge :
    Surjective (back red₀ prod₀) ∧ Surjective (forward red₀ prod₀) ∧
    IsPGroup p (forward red₀ prod₀).ker := by
  refine ⟨back_onto _ _ (selectedProduct_onto q hq P main tables b c models D s hs hk polar),
    forward_onto _ _ (QuotientGroup.mk'_surjective _),forward_primary _ _ ?_⟩
  rw [reduceAxes,QuotientGroup.ker_mk']
  exact selected_primary q hq P A main hw tables b σ f data c hb (degree_depth D)

end Passive

end Mixed
end GI.LogSquared.Positions
end

