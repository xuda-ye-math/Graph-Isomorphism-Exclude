module

public import GIReduce.LogSquared.Positions.TreePassiveRoundPairedState

@[expose] public section

/-!
# Discharge all child codes at a resolved switch and account for every translate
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
local notation "B₀" => retained q P (discarded P tables b z.r)
local notation "π₀" => remainder q P (discarded P tables b z.r)
local notation "red₀" => reduceAxes π₀ (Fintype.card (Points v.P.T Y)^2)
local notation "tails₀" => keepTails q P (discarded P tables b z.r) tables v.q.seeds.entries
  (2^(indexRate a (dropRate b) * v.P.widthSum))
local notation "pairs₀" => resolvedPairs v q hq hr P tables main c gap cp ht hradius b hb facts
local notation "kernel₀" => resolvedPairs_bound v q hq hr P tables main c gap cp ht hradius b hb facts
local notation "prod₀" => retainedProduct v q hq hr P tables main c gap cp ht hradius b hb facts
local notation "bridge₀" => resolved_bridge v q hq hr P tables main c gap cp ht hradius b hb facts
local notation "keep₀" => (Domain.restrict (v.domain.restrict B₀) (MonoidHom.ker π₀))
local notation "pick₀" => (fun j : Survivors P tables b z.r => Subtype.val j)
variable {ℓ : ℕ} (hs : Small ℓ v.q.H)
variable (S : PanelState p ℓ v.P) (U : Bases v)

def resolvedChildren : ResolvedCodes v q hq hr P tables main c gap cp ht hradius b hb facts hs (panelEncoding p ℓ) :=
  let _ := remainder_solvable q P (discarded P tables b z.r)
  pairedCodes v q hq P pick₀ Subtype.val_injective pairs₀ kernel₀ main gap hs S
    B₀ red₀ prod₀ keep₀ (bridge₀).2.2.2.2

local notation "children₀" => resolvedChildren v q hq hr P tables main c gap cp ht hradius b hb facts hs S

def stateChange : Switch (panelEncoding p ℓ) v (pairRate 1) :=
  resolvedSwitch v q hq hr P tables main c gap cp ht hradius b hb facts hs children₀ U

local notation "step₀" => stateChange v q hq hr P tables main c gap cp ht hradius b hb facts hs S U

theorem state_exponent :
    (step₀).bound ≤ indexRate a (dropRate b) * v.P.widthSum :=
  Nat.clog_le_of_le_pow (bridge₀).2.1

theorem state_requests (f : ∀ j, ((step₀).next j).child.Output) :
    (((step₀).plan.requests f).map fun j => ((step₀).next j).child.d).sum ≤
      (tails₀).length * v.d :=
  let _ := remainder_solvable q P (discarded P tables b z.r)
  Cut.primary_sum v q hq P pick₀ Subtype.val_injective pairs₀ kernel₀ main gap hs
    B₀ red₀ prod₀ keep₀ (bridge₀).2.2.2.2 children₀ U tails₀ (bridge₀).1
    (retained_onto v q hq hr P tables main c gap cp ht hradius b hb facts) f

end Passive

end Mixed
end GI.LogSquared.Positions
end

