module

public import GIReduce.LogSquared.Positions.TreePassiveRoundCharge

@[expose] public section

/-!
# Run the transversal up to the proved width allowance and charge the realized exponent
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z z' : Limits}
    {t C W j : ℕ}
variable {R : Encoding p} [Fintype Y] [DecidableEq Y]
open GI.Service GI.LogSquared.Coordinates
variable (v : Instance p Y z) (U : Bases v)
open GI.RadicalFree
attribute [local instance] Instance.eqGroup
variable {F : Type} [Group F] (q : v.q.H →* F)
    (P : ∀ M : minima F, Power M) [Fintype (minima F)]
    [∀ i, DecidableEq (simpleType P i)] (omitSet : Finset (Index P))
    (screen : v.q.H → Bool) (ok : ∀ g, screen g ↔ g ∈ layer q P)
variable {Q X : Type} [Group Q] [Group X] (π : ↥(retained q P omitSet) →* Q)
variable (η : X →* Q) (he : Function.Surjective η)
    {J : Type} (L : J → Landing R v C)
variable (plan : ∀ g : v.q.H, Query (fun i => (L i).child.Output) (bridgeReply v (retained q P omitSet) π η g))
variable (one : ∀ f g, (((plan g).requests f).map (fun i => (L i).child.d)).sum ≤ v.d)
variable (cap : ℕ) (charge : Nat.clog 2 ((retained q P omitSet)).index ≤ cap)

def retainedChange : Switch R v C := by
  with_reducible
    exact indexedChange (Q := Q) (X := X) (J := J) (R := R) (C := C) v U (retained q P omitSet) π η he L plan one (retainTest q P omitSet screen ok)
        (retainTest_ok q P omitSet screen ok) (2^cap)
        ((Nat.le_pow_clog (by decide) ((retained q P omitSet)).index).trans (Nat.pow_le_pow_right (by decide) charge))

theorem retainedChange_bound :
    (retainedChange (Q := Q) (X := X) (J := J) (R := R) (C := C) v U q P omitSet screen ok π η he L plan one cap charge).bound ≤ cap := by
  unfold retainedChange
  with_reducible rw [change_exponent]
  exact charge

end Passive

end Mixed
end GI.LogSquared.Positions
end

