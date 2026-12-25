module

public import GIReduce.Bound.Ordinary.Matching.Charge
public import GIReduce.Bound.Ordinary.Layers.Path

@[expose] public section

/-!
# Extending a mixed path by projected matching steps

An existing successful step is retained. Only an old obstruction
starts a new test. The next search begins strictly farther up the
fixed kernel, so every step is covered by the same rank bound.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Bound GI.Faithful.Layer GI.Simple

variable {d a : ℕ} {j : Internal d} (F : Frame j) (hd : 5 ≤ d) (c : Rules)
    (ord : ExceptionalOrder.{0} d a) (B U : Slice (j.single hd).J)

inductive Step where
  | prior (m : Layers.Mode F hd c B U)
  | matched (w : PerfectStep B U) (hu : U.group ≤ F.kernel) (h : Available F c w ord)

inductive Failure where
  | vector (v : B.VectorLayer U)
      (large : (d+2+Nat.clog 2 (j.single hd).measure)^c.index < Nat.clog 2 (B.width U))
  | chief (w : PerfectStep B U)
      (wide : (F.meanCount hd+1)*c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)
        < w.multiplicity) (blocked : ¬Available F c w ord)

structure Obstacle where
  z : B.Found (F.goal hd)
  large : Frame.allowance (j := j) hd < B.width z.upper
  hard : B.NoSolvable z.upper
  reason : Failure F hd c ord B z.upper

abbrev Chain := Layers.Path (F.goal hd) (Frame.allowance (j := j) hd)
  (Step F hd c ord) (Obstacle F hd c ord)

variable {F hd c B U}

def extend : {B : Slice (j.single hd).J} → Layers.Chain F hd c B → Chain F hd c ord B
  | _, .done p he => .done p he
  | _, .step p z m next => .step p z (.prior m) (extend next)
  | _, .stop p h =>
    match h.reason with
    | .vector v large => .stop p ⟨h.z,h.large,h.hard,.vector v large⟩
    | .chief w wide =>
      if he : Available F c w ord then
        .step p h.z (.matched w h.z.small he)
          (extend (Layers.Chain.build F hd c h.z.upper
            (w.above.trans h.z.strict.le) h.z.small))
      else .stop p ⟨h.z,h.large,h.hard,.chief w wide he⟩
termination_by B _ => (F.goal hd).rank - B.rank
decreasing_by
  all_goals
    rename_i B
    have ht : B.group < _ := lt_of_le_of_lt p.ascending (by first | exact z.strict | exact h.z.strict)
    have hs := B.rank_mono _ ht
    have hq := B.rank_mono (F.goal hd) (lt_of_lt_of_le ht (by first | exact z.small | exact h.z.small))
    omega

theorem extends_last (p : Layers.Chain F hd c B) : p.last.group ≤ (extend ord p).last.group := by
  induction p with
  | done => rw [extend]; exact le_rfl
  | step r z m next ih => rw [extend]; exact ih
  | stop r h =>
    rw [extend]
    split
    · exact le_rfl
    split
    · rw [Layers.Path.last,Layers.Path.last]
      exact h.z.strict.le.trans (Layers.Path.ascending _)
    exact le_rfl

abbrev start (F : Frame j) (hd : 5 ≤ d) (c : Rules) (ord : ExceptionalOrder.{0} d a) :=
  extend ord (Layers.start F hd c)

theorem round_bound (p : Chain F hd c ord B) : p.rounds ≤ j.measure^3 := by
  apply p.rounds_bound.trans
  have hm := (by decide : 2 ≤ 16).trans j.min_measure
  exact GI.Tables.Size.plus hm (Nat.pow_le_pow_left j.degree_le_measure 2)
    (GI.Tables.Size.one (by omega : 1 ≤ j.measure))

end GI.Faithful.Ordinary.Matching
