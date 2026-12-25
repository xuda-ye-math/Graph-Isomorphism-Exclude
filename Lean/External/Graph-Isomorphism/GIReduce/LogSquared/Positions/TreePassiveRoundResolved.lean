module

public import GIReduce.LogSquared.Positions.TreePassiveRoundFrameFour

@[expose] public section

/-!
# All four choices of the model use the same absolute kernel exponent one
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

def resolvedProduct :=
  frameProduct v q hq hr P tables main c gap cp ht hradius b hb (k := 1) le_rfl four₀

local notation "prod₀" => resolvedProduct v q hq hr P tables main c gap cp ht hradius b hb facts

theorem resolved_bridge :
    Covers B₀ tails₀ ∧ (tails₀).length ≤ 2^(indexRate a (dropRate b) * v.P.widthSum) ∧
    Surjective (back red₀ prod₀) ∧ Surjective (forward red₀ prod₀) ∧
    IsPGroup p (forward red₀ prod₀).ker :=
  frame_bridge v q hq hr P tables main c gap cp ht hradius b hb (k := 1) le_rfl four₀

variable {C : ℕ} {R : Encoding p} (U : Bases v) {J : Type} (L : J → Landing R v C)
    (plan : ∀ g : v.q.H, Query (fun i => (L i).child.Output)
      (bridgeReply v (retained q P (discarded P tables b z.r))
        (reduceAxes (remainder q P (discarded P tables b z.r)) (Fintype.card (Points v.P.T Y)^2))
        (resolvedProduct v q hq hr P tables main c gap cp ht hradius b hb facts) g))
    (one : ∀ f g, (((plan g).requests f).map (fun i => (L i).child.d)).sum ≤ v.d)

def resolvedChange : Switch R v C :=
  frameChange v q hq hr P tables main c gap cp ht hradius b hb (k := 1) le_rfl four₀
    U L plan one

theorem resolved_bound :
    (resolvedChange v q hq hr P tables main c gap cp ht hradius b hb facts U L plan one).bound ≤
      indexRate a (dropRate b) * v.P.widthSum :=
  frame_exponent v q hq hr P tables main c gap cp ht hradius b hb (k := 1) le_rfl four₀
    U L plan one

end Passive

end Mixed
end GI.LogSquared.Positions
end

