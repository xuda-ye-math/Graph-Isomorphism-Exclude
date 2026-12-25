module

public import GIReduce.LogSquared.Positions.TreePassiveRoundReadProduct
public import GIReduce.LogSquared.Positions.TreeCutCornerSwitch

@[expose] public section

/-!
# The actual paired factors underneath the scanned product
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
open Subgroup

variable {I : Type} (A : Named G I)
    [Finite G] [∀ i, Finite (A.E i)] (main : CFSG)
    {r : ℕ} (hw : ∀ i, A.width i ≤ r)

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
local notation "depthX" => Fintype.card X^2
local notation "models₀" => readSelected q hq P A main hw tables b σ f data c hb (p := p)
attribute [local instance] jointDefect_normal

local notation "polar₀" => polar_transfer q hq P A main hw tables b σ f data c hb (p := p)
  (X := X) polar

def readPairs := selectedPairs q hq P main tables b c models₀ D s hs hk polar₀

theorem readPairs_bound (j : Survivors P tables b r) :
    (readPairs q hq P A main hw tables b σ f data c hb D s hs hk polar j).KernelBound k :=
  selectedPairs_bound q hq P main tables b c models₀ D s hs hk polar₀ j

end Passive

end Mixed
end GI.LogSquared.Positions
end

