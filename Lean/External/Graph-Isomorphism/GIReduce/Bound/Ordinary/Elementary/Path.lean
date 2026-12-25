module

public import GIReduce.Bound.Ordinary.Elementary.Aggregate
public import GIReduce.Bound.Ordinary.Matching.Blocked

@[expose] public section

/-!
# Continuing the matching path through all large elementary obstacles

Retain every earlier affine, diagonal and projected step. At a
large elementary failure, cross the section by the classified
dialogue and restart the previous search strictly higher in the
same frame. Only wide perfect failures can stop the resulting path.
-/

namespace GI.Faithful.Ordinary.Elementary.Completion

open GI.Faithful.Layer GI.Simple

variable {d a : ℕ} {j : Internal d} (F : Frame j) (hd : 5 ≤ d)
    (c : Rules) (ord : ExceptionalOrder.{0} d a) (B U : Slice (j.single hd).J)

inductive Step where
  | known (m : Matching.Step F hd c ord B U)
  | large (hb : j.cover.denominator ≤ B.group) (hu : U.group ≤ F.kernel)
      (v : B.VectorLayer U)

structure Obstacle where
  z : B.Found (F.goal hd)
  large : Frame.allowance (j := j) hd < B.width z.upper
  hard : B.NoSolvable z.upper
  chief : PerfectStep B z.upper
  wide : (F.meanCount hd+1)*c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure+1) <
    chief.multiplicity
  blocked : ¬ Matching.Available F c chief ord

abbrev Chain := Layers.Path (F.goal hd) (Frame.allowance (j := j) hd)
  (Step F hd c ord) (Obstacle F hd c ord)

variable {F hd c ord B U}

def extend : {B : Slice (j.single hd).J} → j.cover.denominator ≤ B.group →
    Matching.Chain F hd c ord B → Chain F hd c ord B
  | _, _, .done p h => .done p h
  | _, hb, .step p z m next =>
    .step p z (.known m) (extend ((hb.trans p.ascending).trans z.strict.le) next)
  | _, hb, .stop p h =>
    match h.reason with
    | .chief w wide blocked => .stop p ⟨h.z,h.large,h.hard,w,wide,blocked⟩
    | .vector v _large =>
      let hl := hb.trans p.ascending
      let hu := hl.trans h.z.strict.le
      .step p h.z (.large hl h.z.small v)
        (extend hu (Matching.extend ord (Layers.Chain.build F hd c h.z.upper hu h.z.small)))
termination_by B _ _ => (F.goal hd).rank - B.rank
decreasing_by
  all_goals
    rename_i B
    have ht : B.group < _ := lt_of_le_of_lt p.ascending (by first | exact z.strict | exact h.z.strict)
    have hs := B.rank_mono _ ht
    have hq := B.rank_mono (F.goal hd) (lt_of_lt_of_le ht (by first | exact z.small | exact h.z.small))
    omega

theorem extends_last (hb : j.cover.denominator ≤ B.group) (p : Matching.Chain F hd c ord B) :
    p.last.group ≤ (extend hb p).last.group := by
  induction p with
  | done => rw [extend]; exact le_rfl
  | step r z m next ih => rw [extend]; exact ih _
  | stop r h =>
    rw [extend]
    split
    · exact le_rfl
    · exact h.z.strict.le.trans (Layers.Path.ascending _)

abbrev start (F : Frame j) (hd : 5 ≤ d) (c : Rules) (ord : ExceptionalOrder.{0} d a) :=
  extend le_rfl (Matching.start F hd c ord)

theorem round_bound (p : Chain F hd c ord B) : p.rounds ≤ j.measure^3 := by
  apply p.rounds_bound.trans
  have hm := (by decide : 2 ≤ 16).trans j.min_measure
  exact GI.Tables.Size.plus hm (Nat.pow_le_pow_left j.degree_le_measure 2)
    (GI.Tables.Size.one (by omega : 1 ≤ j.measure))

theorem reaches (hm : F.m ≤ c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)) :
    (start F hd c ord).last.group = F.kernel := by
  by_contra hn
  let p := start F hd c ord
  let h := p.obstruction hn
  have hw : p.last.width h.z.upper ≤ Nat.card F.project.range :=
    (Stairs.width_mono (Slice.start (j.single hd).J) _ _ (F.goal hd)
      p.ascending h.z.strict.le h.z.small).trans_eq (F.width hd)
  apply h.wide.not_ge
  rw [F.meanCount_eq,Nat.mul_comm]
  exact h.chief.multiplicity_le.trans ((Nat.clog_mono_right 2 hw).trans
    (F.kernelLog_mean.trans (Nat.mul_le_mul_right _ hm)))

theorem whole_reaches : (start (whole j) hd c ord).last.group = (whole j).kernel :=
  reaches (c.base.pos (Scales.mk d).P_pos (Nat.succ_pos _))

end GI.Faithful.Ordinary.Elementary.Completion
