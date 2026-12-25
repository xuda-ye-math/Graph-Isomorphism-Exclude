module

public import GIReduce.Bound.LogSquared.Marks.Early

@[expose] public section

/-!
# Local allowance for the two early restorations

The fourth-power sum needs only the mass of the first stage.
The second stage remains free to use its own allowance.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Marks
open GI.Height GI.Faithful GI.Faithful.Ordinary GI.Faithful.Rows
open GI.Tables.Fixed GI.Simple
variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.LogSquared.Wide.Track
variable {F} {e a : ℕ} {u v : Internal d} {R : Frame u} {H : Frame v}

open GI.Faithful.Linked
variable (main : GI.CFSG) (x : F.RowSource) (h : x.Contains false)
    (A : (x.presented false).Side) (ha : x.Aligned false A)
    (z : GeneratorCoset (side false x A).presented.grouped.P.hull)

include main h in
theorem active_bound :
    ∑ i : x.Row false, mass ((presented false x).Local i) ≤ 20480 * F.activeMass false := by
  apply le_trans _ (x.sum_rows false h (fun i => x.classified_size main.factors false i h))
  exact le_of_eq (Finset.sum_congr rfl (fun i _ => mass.congr (localEquiv false x i)))

variable {A} {B : (x.presented false).Side}
include main h in
theorem early_mass (q : (side false x A).Ticket (side false x B)) :
    q.frame.taskMass ≤ 20480 * F.activeMass false := by
  cases q with
  | first w =>
    exact ((side false x A).mass_bound (w.project ((side false x A).left (side false x B)))).trans
      (active_bound main x h)
  | second w =>
    exact ((side false x B).mass_bound (w.project ((side false x A).right (side false x B)))).trans
      (active_bound main x h)

end GI.LogSquared.Marks
end
