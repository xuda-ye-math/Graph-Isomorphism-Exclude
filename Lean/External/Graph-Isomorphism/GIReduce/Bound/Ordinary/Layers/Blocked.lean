module

public import GIReduce.Bound.Ordinary.Layers.Perform

@[expose] public section

/-!
# The remaining ordinary cases

A wide perfect layer can occur only in a frame with many original
factors. In particular every unresolved single-factor task contains
a large elementary section with no solvable action quotient.
-/

namespace GI.Faithful.Ordinary.Layers

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d} {c : Rules}

structure Blocked (F : Frame j) (hd : 5 ≤ d) (c : Rules) : Prop extends F.Hard hd c where
  tooLargeAfter : ¬ Fits F hd c

namespace Blocked

variable (h : Blocked F hd c)

def obstacle (h : Blocked F hd c) : Obstacle F hd c (start F hd c).last :=
  (start F hd c).obstruction (fun he => h.tooLargeAfter (fits_of_reached F hd c he))

theorem small_width :
    (start F hd c).last.width h.obstacle.z.upper ≤ Nat.card F.project.range :=
  (Stairs.width_mono (Slice.start (j.single hd).J) _ _ (F.goal hd)
    (start F hd c).ascending h.obstacle.z.strict.le h.obstacle.z.small).trans_eq (F.width hd)

theorem narrow (w : PerfectStep (start F hd c).last h.obstacle.z.upper)
    (hm : F.m ≤ c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)) :
    Perfect.Narrow F hd c w := by
  unfold Perfect.Narrow
  rw [F.meanCount_eq,Nat.mul_comm]
  exact w.multiplicity_le.trans ((Nat.clog_mono_right 2 h.small_width).trans
    (F.kernelLog_mean.trans (Nat.mul_le_mul_right _ hm)))

theorem elementary
    (hm : F.m ≤ c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)) :
    Nonempty ((start F hd c).last.VectorLayer h.obstacle.z.upper) ∧
      (d+2+Nat.clog 2 (j.single hd).measure)^c.index <
        Nat.clog 2 ((start F hd c).last.width h.obstacle.z.upper) := by
  cases h.obstacle.reason with
  | vector v hv => exact ⟨⟨v⟩,hv⟩
  | chief w hw => exact False.elim (hw.not_ge (h.narrow w hm))

theorem whole_elementary (h : Blocked (whole j) hd c) :
    let B := (start (whole j) hd c).last
    let U := h.obstacle.z.upper
    B.group < U.group ∧ Nonempty (B.VectorLayer U) ∧ B.NoSolvable U ∧
      Frame.allowance (j := j) hd < B.width U ∧
      (d+2+Nat.clog 2 (j.single hd).measure)^c.index < Nat.clog 2 (B.width U) := by
  obtain ⟨hv,hl⟩ := h.elementary (c.base.pos (Scales.mk d).P_pos (Nat.succ_pos _))
  exact ⟨h.obstacle.z.strict,hv,h.obstacle.hard,h.obstacle.large,hl⟩

end Blocked

end GI.Faithful.Ordinary.Layers
