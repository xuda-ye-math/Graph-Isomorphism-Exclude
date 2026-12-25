module

public import GIReduce.Bound.LogSquared.Active.Area

@[expose] public section

/-!
# Installing all orbit comparisons and the top match at fixed exponents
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

def priced (B : Cells q z R (Early.rules e w A C) w u (Cost.workFee j m) (Cost.limit j t)) :
    First q z R (Early.rules e w A C) w u (Cost.workFee j (Equations.topWork r w b m))
      (Cost.limit j (Equations.topCalls r w t)) := by
  let D := first q main z hn ht hs (Early.ready R A C hw hu)
    (Hierarchy.atOrigin fee main he r hd hf) (gridRoom hg hd hr) B
  apply First.charge q z D fee
  · exact (budget (area_le q z hn hg) fee (Equations.scanBound F.degree) _ _).trans
      (Equations.work_bound (F := F) fee r hf hr hg)
  · apply le_trans _ (Equations.calls_bound (j := j) r hr t)
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (area_le q z hn hg)) _).trans
      (Nat.le_add_left _ _)

abbrev LocalCells (y : Track.Ticket R e) (c : Rules) (hd : 5 ≤ d) (w u k work calls : ℕ) :=
  ∀ {g : Internal d} (F : Frame g), Mixed.Source y.frame F → F.Exact →
    g.measure ≤ Cost.extent j e ^ 10 → ∀ q : Affine.Raw.Item F hd,
    q.Inside (F.partSlice (some false)) F.leftover → ¬ q.task.topOnly F →
    Equations.Hard q k → ∀ z : q.task.leaf.job.Seed,
    ¬ GI.Vector.Affine.Principal q.task.leaf.frame.action q.task.leaf.job.f →
    Cells q z R c w u work calls

def tables (B : LocalCells y (Early.rules e w A C) hd w u k (Cost.workFee j m) (Cost.limit j t)) :
    Active.TablesAt y (Early.rules e w A C) hd w u k
      (Cost.workFee j (Equations.topWork r w b m)) (Cost.limit j (Equations.topCalls r w t)) := by
  intro g F hs ht hg q hi ha h z hn
  exact priced q main z hn ht hs hg A C hw hu fee r he hf hr (B F hs ht hg q hi ha h z hn)


end GI.LogSquared.Wide.Active
end
