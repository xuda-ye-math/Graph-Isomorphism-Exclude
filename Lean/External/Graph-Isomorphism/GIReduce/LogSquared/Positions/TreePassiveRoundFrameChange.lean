module

public import GIReduce.LogSquared.Positions.TreePassiveRoundFrameProduct

@[expose] public section

/-!
# Only the actual number of cosets multiplies the translated comparison budget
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

local notation "prod₀" => frameProduct v q hq hr P tables main c gap cp ht hradius b hb hk polar
local notation "ok₀" => frame_bridge v q hq hr P tables main c gap cp ht hradius b hb hk polar
variable {C : ℕ} {R : Encoding p} (U : Bases v) {J : Type} (L : J → Landing R v C)
    (plan : ∀ g : v.q.H, Query (fun i => (L i).child.Output)
      (bridgeReply v (retained q P (discarded P tables b z.r))
        (reduceAxes (remainder q P (discarded P tables b z.r)) (Fintype.card (Points v.P.T Y)^2))
        (frameProduct v q hq hr P tables main c gap cp ht hradius b hb hk polar) g))
    (one : ∀ f g, (((plan g).requests f).map (fun i => (L i).child.d)).sum ≤ v.d)

theorem product_of_projection {A B K : Type} [Group A] [Group B] [Group K]
    {π : A →* K} {η : B →* K} (hp : Surjective π)
    (hb : Surjective (back π η)) : Surjective η := by
  intro x
  obtain ⟨a,rfl⟩ := hp x
  obtain ⟨g,rfl⟩ := hb a
  exact ⟨forward π η g,(bridge_agree π η g).symm⟩

theorem frameProduct_onto : Surjective prod₀ :=
  product_of_projection (QuotientGroup.mk'_surjective _) (ok₀).2.2.1

local notation "onto₀" => frameProduct_onto v q hq hr P tables main c gap cp ht hradius b hb hk polar

def frameChange : Switch R v C :=
  assembleChange v U B₀ tails₀ (ok₀).1 red₀ prod₀ onto₀ L plan one
    (Nat.clog 2 (tails₀).length) (Nat.le_pow_clog (by decide) _)

local notation "step₀" => frameChange v q hq hr P tables main c gap cp ht hradius b hb hk polar
  U L plan one

theorem frame_exponent :
    (step₀).bound ≤ indexRate a (dropRate b) * v.P.widthSum :=
  Nat.clog_le_of_le_pow (ok₀).2.1

theorem frame_requests (f : ∀ j, (L j).child.Output) :
    (((step₀).plan.requests f).map fun j => (L j).child.d).sum ≤ (tails₀).length * v.d :=
  translated_sum v U B₀ tails₀ (ok₀).1 red₀ prod₀ onto₀ L plan one f

end Passive

end Mixed
end GI.LogSquared.Positions
end

