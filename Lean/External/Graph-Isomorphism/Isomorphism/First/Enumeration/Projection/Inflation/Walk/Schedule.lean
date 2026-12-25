module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Schedule
public import GIReduce.Bound.Enumeration.Inflation.Projection
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Bounds

@[expose] public section

/-!
# Queue order and bounds for a computed chain
-/

namespace GI.RAM.QuarticProjection.Inflation.Walk

open GI.Faithful GI.Faithful.Layer GI.Tables
open GI.Faithful.Inflated (Mode Chain)
open GI.Enumeration.Inflation (capacity enough ordinary_le)

variable {d cap : ℕ} {J : TopBase d} {B U : Slice J}

variable {i N : ℕ} {t : TopQuestion d} (hd : 5 ≤ d) (h : BeyondPowers i N t)
    {L V : Slice t.J}

include hd h

theorem row_bound_enumeration (m : Mode cap L V) :
    (Driver.frame (row L V m)).length ≤ (capacity d i N)^5 := by
  have hC := enough (d := d) i (t.min_measure.trans h.1.1.1.1)
  have h₂ : 2 ≤ capacity d i N := by omega
  apply frame_bound hC
  rw [row,List.length_append,List.length_append,tag_size]
  exact Size.plus h₂ (Size.one h₂) (Size.plus h₂
    (frame_bound hC (Size.one (slice_bound_enumeration hd h L))) (Size.one (slice_bound_enumeration hd h V)))

theorem level_bound_enumeration (P : Chain cap L) : P.levels ≤ capacity d i N := by
  have ht := t.degree_le
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have h₁ := Size.plus h₂ (Nat.pow_le_pow_left (by omega : t.J.degree ≤ t.measure) 2)
    (Size.one (by omega : 1 ≤ t.measure))
  exact P.levels_bound.trans ((Size.up h₂ h₁ (by decide : 3 ≤ 26)).trans
    ((Layer.base t h.1.1.1.1).trans (ordinary_le hd i N)))

theorem plan_bound_enumeration (P : Chain cap L) : (plan P).length ≤ (capacity d i N)^6 := by
  have hC := enough (d := d) i (t.min_measure.trans h.1.1.1.1)
  suffices hv : (plan P).length ≤ P.levels * (capacity d i N)^5 from
    hv.trans (Size.mul (Size.one (level_bound_enumeration hd h P)) le_rfl)
  induction P with
  | done B ht =>
    rw [plan,Chain.levels,one_mul]
    exact Size.up (by omega) (frame_bound hC (Size.one (slice_bound_enumeration hd h B))) (by decide)
  | step B z m tail ih =>
    rw [plan,Chain.levels,Nat.succ_mul,List.length_append]
    exact Nat.add_le_add ih (row_bound_enumeration hd h m)

theorem queue_bound_enumeration (P : Chain cap L) : (schedule P).length ≤ (capacity d i N)^6 := by
  have hl := plan_bound_enumeration hd h P
  rw [schedule_eq,List.length_append] at hl
  exact (Nat.le_add_left _ _).trans hl

end GI.RAM.QuarticProjection.Inflation.Walk
