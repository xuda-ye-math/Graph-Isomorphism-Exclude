module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Height.Supported.Cost

@[expose] public section

/-!
# Restorations that start in the second copy

The duplicate exists only inside the two-stage algorithm. Its
mass is paid twice at most, and its potential does not exceed the
original one. The resulting edge points directly to the parent.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Tasks GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} (F : Frame j) (w : GeneratorCoset F.Fiber)
    (x : (F.originalFrame w).RowSource) (A : (x.presented true).Side)
    (L : A.presented.Late (F.originalFrame w).taskPotential)
    (z : GeneratorCoset A.projection.hull)

private theorem extend_step {u v : Internal d} {H : Frame u} {K : Frame v}
    (h : Label.Step H.taskLabel K.taskLabel) (hp : K.taskPotential ≤ F.taskPotential) :
    Label.Step H.taskLabel F.taskLabel := by
  have hh : H.taskPotential + 1/2^15 ≤ K.taskPotential := h.2
  exact ⟨h.1,hh.trans hp⟩

theorem copy_late_step (hm : 0 < (L.frame z).taskMass) :
    Label.Step (L.frame z).taskLabel F.taskLabel :=
  extend_step F (x.late_step A L z hm) (F.original_potential w)

theorem copy_late_edge (models : GI.CFSG.Factors) (h : x.Contains true)
    (ord : Simple.ExceptionalOrder.{0} d a) (hm : 0 < (L.frame z).taskMass) :
    F.OrdinaryEdge (L.frame z) a where
  exact _ := L.frame_exact z
  compact := L.request_compact z
  top := (x.late_top A L z).trans (F.paired_top _ F.bundled_start w).le
  degree := le_rfl
  localOrder := (x.late_order A L z).trans (F.paired_maxLog _ F.bundled_start w)
  positive := hm
  step := F.copy_late_step w x A L z hm
  mass := by
    apply (x.late_restoration_mass A L z models h).trans
    have ht := ((F.originalFrame w).active_mass true).trans (F.original_mass_le w)
    apply (Nat.mul_le_mul_left _ ht).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  domain := Or.inr (by
    apply (x.late_degree A L z ord).trans
    apply Nat.add_le_add_left
    exact (Nat.mul_le_mul_left _ (F.original_mass_le w)).trans_eq (mul_left_comm _ _ _))

end GI.Faithful.Ordinary.Frame
