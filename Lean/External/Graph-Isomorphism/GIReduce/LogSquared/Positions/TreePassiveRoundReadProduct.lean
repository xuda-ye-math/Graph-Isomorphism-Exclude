module

public import GIReduce.LogSquared.Positions.TreePassiveRoundScanCover

@[expose] public section

/-!
# Install the scanned matrix models without asking the caller for a family of covers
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

variable {Z : Type} [Group Z] {U : I → Type} [∀ i, Group (U i)]
    (σ : G →* Z) (f : ∀ i, G →* U i) (data : Labels A σ f)

variable (c : CoverFacts) (hb : 512 ≤ b)
    [Group.IsSolvable q.ker] [Group.IsSolvable σ.range]
    {p : ℕ} [Fact p.Prime] [∀ i, CharP (A.E i) p]
open GI.Service
variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X)
    [DecidableEq (Survivors P tables b r)] [Fintype (Survivors P tables b r)]
    (s : List (retained q P (discarded P tables b r))) (hs : listGroup s = ⊤)
    {k : ℕ} (hk : 1 ≤ k)
    (polar : ∀ j : Survivors P tables b r, ∀ M, (pickedModel P tables b j).2 = .quad M →
      Nat.card (imageRead (remainder q P (discarded P tables b r)) (Fintype.card X^2) j).ker ≤
        let a := (pickedModel P tables b j).1.val
        (a.p ^ a.a) ^ (a.m*k))
local notation "π₀" => remainder q P (discarded P tables b r)
local notation "B₀" => retained q P (discarded P tables b r)
local notation "depthX" => Fintype.card X^2
local notation "tabs₀" => (fun j : Survivors P tables b r => tables (Subtype.val j))
local notation "models₀" => readSelected q hq P A main hw tables b σ f data c hb (p := p)
attribute [local instance] jointDefect_normal

omit [Fintype I] [DecidableEq X] [DecidableEq G] [DecidableEq (Survivors P tables b r)]
    [Fintype (Survivors P tables b r)] in
include polar in
theorem polar_transfer (j : Survivors P tables b r) (M)
    (he : (pickedModel P tables b j).2 = .quad M) :
    Nat.card (imageRead π₀ depthX j).ker ≤
      Nat.card (models₀ j).field ^ ((models₀ j).dimension*k) := by
  rw [readSelected_field,readSelected_dimension]
  exact polar j M he

local notation "polar₀" => polar_transfer q hq P A main hw tables b σ f data c hb (p := p)
  (X := X) polar

def readProduct := selectedProduct q hq P main tables b c models₀ D s hs hk polar₀

end Passive

end Mixed
end GI.LogSquared.Positions
end

