module

public import GIReduce.Bound.LogSquared.Active.Question
public import GIReduce.Bound.LogSquared.Wide.Finish
public import GIReduce.Bound.LogSquared.Joined.Bind

@[expose] public section

/-!
# The clipped return path visits at most one reached child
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
variable (p : q.task.OrbitPair F z)

abbrev Ports (y : Track.Ticket R e) (X : Tariff.Auxiliary.{i}) :=
  ∀ a : Question q z r, Fits q z r a →
    (Track.family R e X).Port (Sum.inl y) a.Reply (Good q z hn r a) (q.task.orbitMass F z)

abbrev Post (fee : ℕ) :=
  Fragment go q.Reply (fun v => q.task.OrbitExact F z p → q.Good v)
    True (q.task.orbitMass F z) 0 fee 0

def visit (hp : q.task.OrbitShort F z p) (L : Ports q z hn r y X) (fee : ℕ) :
    Post go q z p fee := by
  cases h : question q z r p with
  | none =>
    exact Fragment.terminal go (.charge fee (.done (answer q z r p none)))
      (fun _ _ _ h₁ => correct q z hn r p h₁ none (by simp [h]))
      (fun _ _ => by rw [Query.localCost,Query.localCost,Nat.add_zero])
      (fun _ _ => le_rfl)
  | some a =>
    let D := direct go (L a (fits q z r p hp a h)) True 0 0 0
    have ok (v : a.Reply) (hv : Good q z hn r a v) (h₁ : q.task.OrbitExact F z p) :
        q.Good (answer q z r p v) := by
      apply correct q z hn r p h₁ v
      intro b hb
      obtain rfl := Option.some.inj (h.symm.trans hb)
      exact hv
    exact (D.finish (answer q z r p) fee ok).price (Nat.zero_add _).le le_rfl


end GI.LogSquared.Wide.Active
end
