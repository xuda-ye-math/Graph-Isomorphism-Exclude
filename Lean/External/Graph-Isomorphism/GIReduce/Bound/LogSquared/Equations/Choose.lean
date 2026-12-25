module

public import GIReduce.Bound.LogSquared.Equations.Size

@[expose] public section

/-!
# Discharging small raw jobs without a recursive visit
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

variable (A : Affine.Irreducible d k) (ha : Affine.Priced A a b)
    (hg : g.measure ≤ Cost.extent j e ^ 10)
    (hp : rate e a b ≤ m)

abbrev Result (work calls : ℕ) :=
  Fragment go q.Reply q.Good (q.Inside (F.partSlice (some false)) F.leftover)
    0 (Nat.clog 2 q.order) work calls

def close (hs : Fits q k) (calls : ℕ) : Result go q (Cost.workFee j m) calls :=
  Fragment.terminal go (.charge (small q A hs).2 (.done (small q A hs).1.answer))
    (fun _ _ _ => correct q A hs)
    (fun _ _ => by
      rw [Query.localCost,Query.localCost,Nat.add_zero]
      exact (charge q A hs ha).trans ((reprice hg hd a b).trans (Cost.embed hp hp)))
    (fun _ _ => Nat.zero_le _)

abbrev Large (go : Respond R e X c w u (Sum.inl y)) (hd : 5 ≤ d) (F : Frame g)
    (k work calls : ℕ) :=
  ∀ q : Affine.Raw.Item F hd, ¬ Fits q k → Result go q work calls

def choose (next : Large go hd F k (Cost.workFee j m) calls) :
    Track.Equation go hd F (Cost.workFee j m) calls := fun q =>
  letI : Decidable (Fits q k) := by unfold Fits; infer_instance
  if hs : Fits q k then close go q A ha hg hp hs calls else next q hs


end GI.LogSquared.Wide.Equations
end
