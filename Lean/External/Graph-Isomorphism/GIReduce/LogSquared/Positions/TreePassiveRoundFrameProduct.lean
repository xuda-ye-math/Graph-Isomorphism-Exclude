module

public import GIReduce.LogSquared.Positions.TreePassiveRoundPanelPrime

@[expose] public section

/-!
# Install the quotient and the enumerated product on the active and passive input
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
    {k : ℕ} (hk : 1 ≤ k)
    (polar : ∀ j : Survivors P tables b z.r, ∀ M, (pickedModel P tables b j).2 = .quad M →
      Nat.card (imageRead (remainder q P (discarded P tables b z.r))
        (Fintype.card (Points v.P.T Y)^2) j).ker ≤
        let u := (pickedModel P tables b j).1.val
        (u.p ^ u.a) ^ (u.m*k))
local notation "axes₀" => named v.P.L v.q.incl
local notation "B₀" => retained q P (discarded P tables b z.r)
local notation "π₀" => remainder q P (discarded P tables b z.r)
local notation "red₀" => reduceAxes π₀ (Fintype.card (Points v.P.T Y)^2)
local notation "tails₀" => keepTails q P (discarded P tables b z.r) tables v.q.seeds.entries
  (2^(indexRate a (dropRate b) * v.P.widthSum))

def frameProduct :=
  let _ : ∀ i, CharP ((axes₀).E i) p := cp
  rootProduct q hq P axes₀ z.t main gap v.P.width tables b
    (perm v.q.incl).toPerm (label v.q.incl) (labeled v.P.L v.q.incl v.q.injective) c hb (p := p)
    v.domain hr v.q.seeds.entries v.q.seeds.top ht hradius hk polar

local notation "prod₀" => frameProduct v q hq hr P tables main c gap cp ht hradius b hb hk polar

theorem frame_bridge :
    Covers B₀ tails₀ ∧ (tails₀).length ≤ 2^(indexRate a (dropRate b) * v.P.widthSum) ∧
    Surjective (back red₀ prod₀) ∧ Surjective (forward red₀ prod₀) ∧
    IsPGroup p (forward red₀ prod₀).ker := by
  let _ : ∀ i, CharP ((axes₀).E i) p := cp
  exact root_bridge q hq P axes₀ z.t main gap v.P.width tables b
    (perm v.q.incl).toPerm (label v.q.incl) (labeled v.P.L v.q.incl v.q.injective) c hb (p := p)
    v.domain hr v.q.seeds.entries v.q.seeds.top ht hradius hk polar

end Passive

end Mixed
end GI.LogSquared.Positions
end

