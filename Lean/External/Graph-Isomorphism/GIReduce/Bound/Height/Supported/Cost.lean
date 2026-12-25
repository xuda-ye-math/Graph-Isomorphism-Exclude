module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Height.Supported.Columns
public import GIReduce.Bound.Ordinary.Enlarge.Paths.Edge

@[expose] public section

/-!
# Costs of a supported restoration on a real side

The only use of classification in the mass estimate is the size
of the ambient homogeneous rows. Potential is already paid by the
support schedule. Both statements apply to every coset submitted
to the internal solver.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Tasks GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (A : (x.presented true).Side) (L : A.presented.Late F.taskPotential)
    (z : GeneratorCoset A.projection.hull)

theorem late_restoration_mass (models : GI.CFSG.Factors) (h : x.Contains true) :
    (L.frame z).taskMass ≤ 20480*F.activeMass true := by
  apply (L.frame_mass z).trans
  apply le_trans _ (x.sum_rows true h fun i => x.classified_size models true i h)
  exact Finset.sum_le_sum fun r _ =>
    (L.schedule.links.child_mass r).trans ((mass.congr (A.identify r)).le.trans (mass.mono _))

theorem late_order : (L.frame z).maxLog ≤ F.maxLog := by
  apply L.frame_order
  intro r
  exact (Nat.clog_mono_right _ ((Nat.card_le_card_of_surjective _
    (QuotientGroup.mk'_surjective _)).trans (A.source_order r))).trans (x.row_log true r)

theorem late_top : (L.frame z).topLog ≤ F.topLog :=
  (L.frame_top z).le.trans x.top_order

private theorem small_step {u : Internal d} (H : Frame u)
    (hp : H.taskPotential + 1/64 ≤ F.taskPotential) :
    Label.Step H.taskLabel F.taskLabel :=
  ⟨H.potential_nonneg,(show H.taskPotential + 1/2^15 ≤ F.taskPotential from
    (add_le_add le_rfl (by norm_num : (1:ℝ)/2^15 ≤ 1/64)).trans hp)⟩

theorem late_step (hm : 0 < (L.frame z).taskMass) :
    Label.Step (L.frame z).taskLabel F.taskLabel :=
  small_step (F := F) (L.frame z) (L.frame_drop z hm)

theorem late_degree (ord : Simple.ExceptionalOrder.{0} d a) :
    (L.request z).degree ≤ F.degree + (Scales.mk d).P ^ Simple.sparseExponent a 0 * F.taskMass :=
  Nat.add_le_add_left ((F.marks_mass true ord).trans
    (Nat.mul_le_mul_left _ (F.active_mass true))) _

theorem late_edge (models : GI.CFSG.Factors) (h : x.Contains true)
    (ord : Simple.ExceptionalOrder.{0} d a) (hm : 0 < (L.frame z).taskMass) :
    F.OrdinaryEdge (L.frame z) a where
  exact _ := L.frame_exact z
  compact := L.request_compact z
  top := x.late_top A L z
  degree := le_rfl
  localOrder := x.late_order A L z
  positive := hm
  step := x.late_step A L z hm
  mass := (x.late_restoration_mass A L z models h).trans
    (Nat.mul_le_mul (by decide) (F.active_mass true))
  domain := Or.inr ((x.late_degree A L z ord).trans
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) _))

end GI.Faithful.Ordinary.Frame.RowSource
