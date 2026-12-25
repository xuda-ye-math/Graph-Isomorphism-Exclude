module

public import GIReduce.Bound.LogSquared.Equations.Bound

@[expose] public section

/-!
# Using the same two services in both affine entry frames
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

open Focused
variable (main : GI.CFSG) (y : Track.Ticket R e) (entry : y.frame.Entry F)
    (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b) (hr : tablePower e ≤ w) (ht : F.Exact)
    (hg : g.measure ≤ Cost.extent j e ^ 10)
    (go : Respond R e X (Early.rules e w A C) w u (Sum.inl y))

abbrev LocalCases (y : Track.Ticket R e) (go : Respond R e X c w u (Sum.inl y))
    (hd : 5 ≤ d) (k work calls : ℕ) :=
  ∀ {g : Internal d} (F : Frame g), Mixed.Source y.frame F → F.Exact → g.measure ≤ Cost.extent j e ^ 10 →
    Active (F := F) (hd := hd) go k work calls

abbrev PairCases (y : Track.Ticket R e) (c : Rules) (hd : 5 ≤ d) (w u k work calls : ℕ) :=
  ∀ {g : Internal d} (F : Frame g), y.frame.Entry F → ∀ ht : F.Exact,
    g.measure ≤ Cost.extent j e ^ 10 → Pairs F ht R c hd w u k work calls

def branches (b p : ℕ) := b + (b + p + 1) + 1

include hf in
theorem overhead (p : ℕ) :
    fee + (fee + Cost.workFee j p) ≤ Cost.workFee j (branches b p) := by
  have h := LogSquaredBudget.sum hf (LogSquaredBudget.sum hf
    (le_refl (LogSquaredBudget p p j.measure d)))
  exact h.trans (Cost.embed (by unfold branches; omega) le_rfl)

def both {p t v : ℕ} (hd : 5 ≤ d) (hp : topWork r w b m ≤ p) (hv : topCalls r w v ≤ t)
    (active : LocalCases y go hd k (Cost.workFee j p) (Cost.limit j t))
    (pairs : PairCases y (Early.rules e w A C) hd w u k (Cost.workFee j m) (Cost.limit j v)) :
    Both y go hd k (Cost.workFee j (branches b p)) (Cost.limit j t) := by
  intro g F en ht hg
  let top := pricedTop main y en.toEntry A C hw hu fee r he hf hr ht hg go (pairs F en.toEntry ht hg)
  let H := divide go ht fee (active F en ht hg)
    (fun a z ho hl => (top a z ho hl).price (Cost.embed hp hp) (at_limit j hv))
  exact fun a z => (H a z).price (overhead fee hf p) le_rfl


end GI.LogSquared.Wide.Equations
end
