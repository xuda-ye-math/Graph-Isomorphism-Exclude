module

public import GIReduce.Bound.LogSquared.Active.Visit

@[expose] public section

/-!
# Absorbing the preliminary mass in the actual equation interval
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Active
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
variable (ha : ¬ q.task.topOnly F)
    (hi : q.Inside (F.partSlice (some false)) F.leftover) (main : GI.CFSG)

open GI.Abelian.Preliminary GI.Vector.Affine
variable (z : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)
variable (r : Mark q z) (ht : F.Exact)

abbrev Pair := { p : q.task.OrbitPair F z // q.task.OrbitShort F z p }

structure First (R : Frame j) (c : Rules) (w u work calls : ℕ) where
  body : Dialogue R c w u (Pair q z)
  valid : ∀ f, Checks f body → q.task.OrbitExact F z (body.run f).val
  prices : ∀ f, body.localCost f ≤ work ∧ (body.requests f).length ≤ calls

variable (A : First q z R c w u work calls) (L : Ports q z hn r y X) (fee : ℕ)

def joined :
    Fragment go q.Reply q.Good True (q.task.orbitMass F z) 0 (work+fee) (calls+0) :=
  Fragment.afterLocal go A.body (fun p => q.task.OrbitExact F z p.val)
    A.valid A.prices (fun p => visit go q z hn r p.val p.property L fee)

include hn in
theorem allowance : (q.task.orbitMass F z : ℝ)^4 + 32 * ((0:ℕ):ℝ)^4 ≤
    ((0:ℕ):ℝ)^4 + 32 * (Nat.clog 2 q.order : ℝ)^4 := by
  norm_num
  exact (q.task.orbitMass_fourth F z hn).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

def perfect : Equations.Result go q (work+fee) calls :=
  let D := joined go q z hn r A L fee
  { body := D.body
    visits := D.visits
    valid f _ := D.valid f True.intro
    localCost f _ := D.localCost f True.intro
    requests f _ := D.requests f True.intro
    fourth f _ := (D.fourth f True.intro).trans (allowance q z hn) }


end GI.LogSquared.Wide.Active
end
