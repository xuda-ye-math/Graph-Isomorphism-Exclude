module

public import GIReduce.LogSquared.Positions.TreePassiveRoundRootPairs
public import GIReduce.LogSquared.Positions.TreePassiveRoundResolved

@[expose] public section

/-!
# The selected factors support the resolved product at kernel exponent one
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module GI.Service
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree GI.LogSquared.Models
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}
    (v : Instance p Y z)
attribute [local instance] Instance.eqGroup jointDefect_normal

attribute [local instance] Instance.finite_source Instance.fields
variable {Q : Type} [Group Q] [Finite Q] [DecidableEq Q]
    (q : v.q.H →* Q) (hq : Surjective q) [Group.IsSolvable q.ker] (hr : RadicalFree Q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    [∀ i, DecidableEq (simpleType P i)] (tables : ∀ i, CoverTable (simpleType P i))
    (main : CFSG) (c : CoverFacts)
    (gap : Gap (named v.P.L v.q.incl) ⊤ z.t)
    (cp : v.P.inPrime p) [Group.IsSolvable (perm v.q.incl).toPerm.range]
    {a : ℕ} (ht : 0 < z.t) (hradius : z.r ≤ a*z.t^8)
    (b : ℕ) (hb : 512 ≤ b)
    [DecidableEq (Survivors P tables b z.r)] [Fintype (Survivors P tables b z.r)]
    (facts : PolarFacts)
local notation "axes₀" => named v.P.L v.q.incl
local notation "B₀" => retained q P (discarded P tables b z.r)
local notation "π₀" => remainder q P (discarded P tables b z.r)
local notation "red₀" => reduceAxes π₀ (Fintype.card (Points v.P.T Y)^2)
local notation "tails₀" => keepTails q P (discarded P tables b z.r) tables v.q.seeds.entries
  (2^(indexRate a (dropRate b) * v.P.widthSum))
local notation "four₀" => frame_one v q hq P tables main c b facts

def resolvedPairs :=
  let _ : ∀ i, CharP ((axes₀).E i) p := cp
  rootPairs q hq P axes₀ z.t main gap v.P.width tables b
    (perm v.q.incl).toPerm (label v.q.incl) (labeled v.P.L v.q.incl v.q.injective) c hb (p := p)
    v.domain hr v.q.seeds.entries v.q.seeds.top ht hradius (k := 1) le_rfl four₀

local notation "pairs₀" => resolvedPairs v q hq hr P tables main c gap cp ht hradius b hb facts
local notation "prod₀" => resolvedProduct v q hq hr P tables main c gap cp ht hradius b hb facts

theorem resolvedPairs_bound (j : Survivors P tables b z.r) :
    (pairs₀ j).KernelBound 1 := by
  let _ : ∀ i, CharP ((axes₀).E i) p := cp
  exact rootPairs_bound q hq P axes₀ z.t main gap v.P.width tables b
    (perm v.q.incl).toPerm (label v.q.incl) (labeled v.P.L v.q.incl v.q.injective) c hb (p := p)
    v.domain hr v.q.seeds.entries v.q.seeds.top ht hradius (k := 1) le_rfl four₀ j

def retainedProduct : Paired.product pairs₀ (π₀).ker →* residual π₀ (Fintype.card (Points v.P.T Y)^2) :=
  prod₀

theorem retained_onto : Surjective (retainedProduct v q hq hr P tables main c gap cp ht hradius b hb facts) :=
  product_of_projection (QuotientGroup.mk'_surjective _)
    (resolved_bridge v q hq hr P tables main c gap cp ht hradius b hb facts).2.2.1

end Passive

end Mixed
end GI.LogSquared.Positions
end

