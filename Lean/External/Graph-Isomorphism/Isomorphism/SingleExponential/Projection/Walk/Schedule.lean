module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Schedule
public import Isomorphism.SingleExponential.Projection.Walk.Bounds

@[expose] public section

/-!
# Queue order and bounds for a computed chain

Rows are appended in reverse traversal order. The induction uses a
suffix of suspended rows, so no repeated copies of the plan need
to be retained on the machine stack.
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Walk

open GI.Faithful GI.Faithful.Layer GI.Tables
open GI.Faithful.Inflated (Mode Chain)
open GI.SingleExponential.Inflation (capacity enough measure_le)

open GI.RAM.QuarticProjection.Inflation (frame_bound)
export GI.RAM.QuarticProjection.Inflation.Walk (terminal schedule schedule_eq tag_size Task)

variable {d cap : ℕ} {J : TopBase d} {B U : Slice J}

variable {i N : ℕ} {t : TopQuestion d} (h : SmallIndex i N t)
    {L V : Slice t.J}

def packet (N : ℕ) (t : TopQuestion d) (L V : Slice t.J) (m : Mode cap L V)
    (z : t.AtSlice V) (trail : Bits) : Task :=
  ⟨capped N t,tag m,slice L,slice V,Cyclic.pairs t z.data,trail,tag_size m⟩

include h

theorem row_bound (m : Mode cap L V) :
    (Driver.frame (row L V m)).length ≤ (capacity d i N)^5 := by
  have hC := enough (d := d) i (t.min_measure.trans h.1)
  have h₂ : 2 ≤ capacity d i N := by omega
  apply frame_bound hC
  rw [row,List.length_append,List.length_append,tag_size]
  exact Size.plus h₂ (Size.one h₂) (Size.plus h₂
    (frame_bound hC (Size.one (slice_bound h L))) (Size.one (slice_bound h V)))

theorem level_bound (P : Chain cap L) : P.levels ≤ capacity d i N := by
  have ht := t.degree_le
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have h₁ := Size.plus h₂ (Nat.pow_le_pow_left (by omega : t.J.degree ≤ t.measure) 2)
    (Size.one (by omega : 1 ≤ t.measure))
  exact P.levels_bound.trans ((Size.up h₂ h₁ (by decide : 3 ≤ 26)).trans
    (measure_le h.1))

theorem plan_bound (P : Chain cap L) : (plan P).length ≤ (capacity d i N)^6 := by
  have hC := enough (d := d) i (t.min_measure.trans h.1)
  suffices hv : (plan P).length ≤ P.levels * (capacity d i N)^5 from
    hv.trans (Size.mul (Size.one (level_bound h P)) le_rfl)
  induction P with
  | done B ht =>
    rw [plan,Chain.levels,one_mul]
    exact Size.up (by omega) (frame_bound hC (Size.one (slice_bound h B))) (by decide)
  | step B z m tail ih =>
    rw [plan,Chain.levels,Nat.succ_mul,List.length_append]
    exact Nat.add_le_add ih (row_bound h m)

theorem queue_bound (P : Chain cap L) : (schedule P).length ≤ (capacity d i N)^6 := by
  have hl := plan_bound h P
  rw [schedule_eq,List.length_append] at hl
  exact (Nat.le_add_left _ _).trans hl

end GI.RAM.QuarticProjection.SingleExponential.Inflation.Walk
