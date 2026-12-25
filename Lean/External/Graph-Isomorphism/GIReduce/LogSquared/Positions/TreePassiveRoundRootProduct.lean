module

public import GIReduce.LogSquared.Positions.TreePassiveRoundRetainedSeeds

@[expose] public section

/-!
# Feed the generators computed at the width cutoff to the actual product map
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
    [Finite Q] [DecidableEq Q] (hr : RadicalFree Q)
    (roots : List G) (htop : listGroup roots = ⊤)
    {a : ℕ} (ht : 0 < t) (hradius : r ≤ a*t^8)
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
local notation "discard₀" => discarded P tables b r
local notation "limit₀" => 2^(indexRate a (dropRate b) * ∑ i, A.width i)

omit [DecidableEq Q] [DecidableEq G] [DecidableEq (Survivors P tables b r)]
    [Fintype (Survivors P tables b r)] in
include main h hw hq ht hradius hr in
theorem keep_limit : (B₀).index ≤ limit₀ :=
  (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide)
    (selected_price q hq P A t main h hw tables b hr ht hradius))

local notation "enough₀" => keep_limit q hq P A t main h hw tables b hr ht hradius
local notation "roots₀" => keepSeeds q P discard₀ tables D roots htop limit₀ enough₀
local notation "top₀" => keepSeeds_top q P discard₀ tables D roots htop limit₀ enough₀

def rootProduct := readProduct q hq P A main hw tables b σ f data c hb (p := p)
  D roots₀ top₀ hk polar

end Passive

end Mixed
end GI.LogSquared.Positions
end

