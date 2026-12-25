module

public import GIReduce.Bound.LogSquared.Active.Priced

@[expose] public section

/-!
# An active solver from linear comparisons and individual affine cells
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

open Focused
variable (z : q.task.leaf.job.Seed)
    (hn : ¬ GI.Vector.Affine.Principal q.task.leaf.frame.action q.task.leaf.job.f)
    (ht : F.Exact) (hs : Mixed.Source y.frame F)
    (hg : g.measure ≤ Cost.extent j e ^ 10)
    (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b) (hr : Equations.tablePower e ≤ w)
    {t : ℕ}

variable (inc : (packets R e hd).Inclusion X) (hwid : ShortClass.degreePower+1 ≤ e)
    (go : Respond R e X (Early.rules e w A C) w u (Sum.inl y))

def install {n h : ℕ} (hp : Equations.branches b (Equations.topWork r w b m) ≤ n)
    (hc : Equations.topCalls r w t ≤ h)
    (lin : Linear y go hd k (Cost.workFee j (Equations.topWork r w b m))
      (Cost.limit j (Equations.topCalls r w t)))
    (B : LocalCells y (Early.rules e w A C) hd w u k (Cost.workFee j m) (Cost.limit j t)) :
    Equations.LocalCases y go hd k (Cost.workFee j n) (Cost.limit j h) := by
  have hf' := Equations.overhead fee hf (Equations.topWork r w b m)
  rw [Nat.add_comm fee (Cost.workFee j _)] at hf'
  intro g F hs ht hg q req ha
  exact (branches go main hwid inc fee lin (tables main A C hw hu fee r he hf hr B)
    F hs ht hg q req ha).price (hf'.trans (Cost.embed hp hp)) (Equations.at_limit j hc)


end GI.LogSquared.Wide.Active
end
