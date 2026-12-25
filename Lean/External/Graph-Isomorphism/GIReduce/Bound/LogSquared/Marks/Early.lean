module

public import GIReduce.Bound.LogSquared.Marks.Descent

@[expose] public section

/-!
# Both first-stage restorations fit the polynomial path bound

The enlarged permutation degree uses the number of retained points.
The child inherits the original top and the original local order cap.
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

variable (he : ShortClass.degreePower+1 ≤ e)
include main he in
theorem early_count :
    count F false ≤ 2 * (Wide.Track.weight d e * F.taskMass) := by
  apply (Nat.le_add_right _ _).trans ( (combined F main).trans ?_)
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < d+2) he)).trans
    (Nat.le_mul_of_pos_left _ (by decide))

theorem to_edge (hs : Tasks.Label.Step H.taskLabel F.taskLabel)
    (hl : H.maxLog ≤ F.maxLog) (ht : H.topLog ≤ F.topLog)
    (hm : H.taskMass ≤ 20480 * F.taskMass) (hd : H.degree = F.degree)
    (hc : v.degree ≤ F.degree + 2 * (Wide.Track.weight d e * F.taskMass)) :
    Edge d (Wide.Track.weight d e) (ordinary F) (ordinary H) := by
  apply Edge.expansion hs (by intro hh; cases hh) hl ht
  exact Growth.reset (hm.trans (Nat.mul_le_mul_right _
    ((by decide : 20480 ≤ 2^49).trans GI.CFSG.Scale.massGrowth_ge))) hd.le H.slotWidth_le hc

include main h ha he in
theorem early_side (hm : 0 < ((side false x A).presented.grouped.frame z).taskMass) :
    Edge d (Wide.Track.weight d e) (ordinary F)
      (ordinary ((side false x A).presented.grouped.frame z)) := by
  let L := side false x A
  have hl := L.order_bound z (M := F.maxLog) (fun i => by
    rw [Nat.card_congr (localEquiv false x i).toEquiv]
    exact x.row_log false i)
  have ht := (L.presented.grouped.frame_top z).le.trans x.top_order
  exact to_edge (step main x h A ha z hm) hl ht
    ((L.mass_bound z).trans (total false x main h)) rfl
    (Nat.add_le_add_left (early_count (F := F) main he) F.degree)

variable {A} {B : (x.presented false).Side} (hb : x.Aligned false B)
include main h ha hb he in
theorem early (q : (side false x A).Ticket (side false x B)) (hm : 0 < q.frame.taskMass) :
    Edge d (Wide.Track.weight d e) (ordinary F) (ordinary q.frame) := by
  cases q with
  | first w =>
    exact early_side main x h A ha (w.project ((side false x A).left (side false x B))) he hm
  | second w =>
    exact early_side main x h B hb (w.project ((side false x A).right (side false x B))) he hm

end GI.LogSquared.Marks
end
