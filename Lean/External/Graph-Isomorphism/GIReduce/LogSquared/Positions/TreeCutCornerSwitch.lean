module

public import GIReduce.LogSquared.Positions.TreeCutCornerDomain

@[expose] public section

/-!
# Install all primary cyclic jobs in the switch to the smaller product
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree Subgroup
variable {p k b : ℕ} [Fact p.Prime] {Y Q I : Type} {z : Limits}
    (v : Instance p Y z) [Group Q] (q : v.q.H →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    [Fintype I] [DecidableEq I] (ι : I → Index P) (hi : Injective ι)
    [∀ i, DecidableEq (simpleType P (ι i))] {w : I → ℕ}
    (D : ∀ i, Paired (simpleType P (ι i)) p (w i))
    (h : ∀ i, (D i).KernelBound k)

variable [Fintype Y] (main : CFSG) (gap : Passive.Gap (named v.P.L v.q.incl) ⊤ z.t)
variable (hs : Small b v.q.H)
open FrameTree
open GI.Service
variable [DecidableEq Y] {Z N W : Type} [Fintype Z] [DecidableEq Z]
    [Group N] [DecidableEq N] [Group.IsSolvable N] [Group W]
    (B : Subgroup v.q.H) (π : B →* W) (η : Paired.product D N →* W)
attribute [local instance] Instance.eqGroup

variable (E : Domain N Z)
open scoped _root_.Classical
local instance pointList : Fintype (pairedPoints v P ι D Z) := by
  letI : ∀ i, Fintype (D i).position := fun i => (D i).table
  unfold pairedPoints
  infer_instance

variable (hp : IsPGroup p (forward π η).ker)
local notation "stage₁" => pairedFibre v P ι D B π η E hp
local notation "base₁" => pairedDomain v P ι D B π η E

local notation "node₁" => fibreChild v q hq P ι hi D h main gap hs B π η base₁ E stage₁

abbrev PrimaryCodes (R : Encoding p) :=
  ∀ i : (stage₁).Job, Passive.Small b (node₁ i).q.H → (node₁ i).Tuned →
    0 < (stage₁).dim i → R (node₁ i)

variable {R : Encoding p}
    (code : PrimaryCodes v q hq P ι hi D h main gap hs B π η E hp R)
    (U : Bases v) (rs : List v.q.H) (cover : Covers B rs) (onto : Surjective η)

def primarySwitch : Switch R v (pairRate k) :=
  fibreSwitch v q hq P ι hi D h main gap hs B π η base₁ E stage₁ code U rs cover onto

local notation "step₁" => primarySwitch v q hq P ι hi D h main gap hs B π η E hp code U rs cover onto

theorem primary_index {m : ℕ} (limit : rs.length ≤ 2^m) : (step₁).bound ≤ m :=
  Nat.clog_le_of_le_pow limit

local notation "land₁" => fibreLand v q hq P ι hi D h main gap hs B π η base₁ E stage₁ code

theorem primary_sum (f : ∀ j, ((step₁).next j).child.Output) :
    (((step₁).plan.requests f).map fun j => ((step₁).next j).child.d).sum ≤ rs.length * v.d :=
  translated_sum v U B rs cover π η onto land₁ (stage₁).plan (stage₁).budget f

end Cut

end Mixed
end GI.LogSquared.Positions
end

