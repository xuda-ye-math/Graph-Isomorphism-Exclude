module

public import GIReduce.Bound.LogSquared.Equations.Projected

@[expose] public section

/-!
# Reducing all top-only jobs to nonzero vector pairs without a recursive visit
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

abbrev Pairs (F : Frame g) (ht : F.Exact) (R : Frame j) (c : Rules)
    (hd : 5 ≤ d) (w u k work calls : ℕ) :=
  ∀ (q : Affine.Raw.Item F hd) (z : Request q k) (ho : q.task.topOnly F),
    cap g hd < 2^F.topLog → Linear (z.through ht ho).frame R c w u work calls

def together (pairs : Pairs F ht R (Early.rules e w A C) hd w u k work calls) :
    TopCases (hd := hd) go ht k
      (fee + (scanBound F.degree + total (rowsBound j e) work
        (Cost.workFee j (Hierarchy.exponent r w b)) fee))
      (count (rowsBound j e) calls (Cost.limit j (Hierarchy.exponent r w 0))) := by
  intro a z ho hl
  let t := z.through ht ho
  have hn := (g.single_size hd).trans (Nat.pow_le_pow_left hg 13)
  rw [← Nat.pow_mul] at hn
  let compare : Service (N := t.frame) (numbering z ht ho) R (Early.rules e w A C) w u (rowsBound j e)
      (Cost.workFee j (Hierarchy.exponent r w b)) (Cost.limit j (Hierarchy.exponent r w 0)) :=
    fun x hx => imageMatch z ht ho main y entry A C hw hu fee r he hf x
      (hx.trans (rows_fit j hr))
  let sol := projectedSolve t.job (numbering z ht ho) (pairs a z ho hl) compare fee main
    (t.simple a.task.leaf.simple) (z.size ht ho) hn rfl
  exact Fragment.terminal go sol.run (fun f _ => sol.correct f)
    (fun f _ => (sol.priced f).1) (fun f _ => (sol.priced f).2)


end GI.LogSquared.Wide.Equations
end
