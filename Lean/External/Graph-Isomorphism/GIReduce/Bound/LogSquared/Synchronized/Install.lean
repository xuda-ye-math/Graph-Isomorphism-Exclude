module

public import GIReduce.Bound.LogSquared.Synchronized.History
public import GIReduce.Bound.LogSquared.Synchronized.Price

@[expose] public section

/-!
# Installing all synchronized attachments at the existing comparison rates
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Synchronized
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Match
open GI.Abelian.Preliminary.Match.Motion GI.FiniteAlgebra.Transport Track Focused
universe v z
open Stages Track.Cost
variable {d e a b w u p m : ℕ} {j : Internal d} {R : Frame j}
    (main : GI.CFSG) (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ workFee j b) (hd : 5 ≤ d)
    (hwk : Hierarchy.comparisonWork r e w a b ≤ p)
    (hcl : Hierarchy.comparisonCalls r e w ≤ m)

def install :
    VectorEntry.Attached R e hd (Early.rules e w A C) w u
      (workFee j (coefficient e a p)) (limit j (Cost.requests e m)) := by
  have hp : Hierarchy.exponent r w b ≤ p :=
    (exponent_bound (a := 12)).trans ((le_max_left _ _).trans hwk)
  have hm : Hierarchy.exponent r w 0 ≤ m := (exponent_bound (a := 9)).trans hcl
  have hb : b ≤ Hierarchy.exponent r w b :=
    (le_max_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hz := hf.trans (Cost.embed (hb.trans hp) (hb.trans hp))
  intro x go
  let D := x.action main hd (Early.ready R A C hw hu)
    (Hierarchy.atOrigin fee main he r hd hf) a fee
    (ordinaryRoom hz) (((Selected.room_price r hf a).trans (Cost.embed hwk hwk)).trans matchingRoom)
    (oneCall (m := m)) ((Selected.call_price r).trans (Joined.more hcl)) go
  exact D.widen go
    ((Nat.add_le_add_left (Nat.add_le_add
      (Nat.add_le_add_left (Cost.embed hp hp) _) le_rfl) _).trans (allowance hz))
    ((Nat.add_le_add_right (Joined.more hm) _).trans fourCalls)

end GI.LogSquared.Wide.Synchronized
end
