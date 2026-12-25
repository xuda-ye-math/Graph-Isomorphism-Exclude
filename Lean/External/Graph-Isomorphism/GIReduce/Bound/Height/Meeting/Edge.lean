module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Height.Meeting.Bounds
public import GIReduce.Bound.Height.Joined.Dispatch

@[expose] public section

/-!
# Charging the common ordinary call to the current recursive node

The entry frame can be the current frame itself or its temporary
two-copy form. The top order, top degree and local orders do not
increase during this transition. The ordinary edge always returns
to the actual current frame.
-/

namespace GI.Faithful.Linked.Presented.Common

variable {G Q : Type} [Group G] [Group Q] [DecidableEq Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q}

/-- Expose the nested subgroup decision without unfolding the parent frame. -/
instance elementEquality (C : x.Common) : DecidableEq C.group := inferInstance

end GI.Faithful.Linked.Presented.Common

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Height GI.Tasks GI.Bound GI.Faithful.Linked

variable {d a : ℕ} {j u : Internal d} {F : Frame j} {R : Frame u}

structure Entry (R : Frame u) (F : Frame j) : Prop where
  top : F.topLog ≤ R.topLog
  degree : F.degree ≤ R.degree
  order : F.maxLog ≤ R.maxLog
  mass : F.taskMass ≤ 2*R.taskMass
  potential : F.taskPotential ≤ R.taskPotential

theorem direct_entry (F : Frame j) : F.Entry F :=
  ⟨le_rfl,le_rfl,le_rfl,Nat.le_mul_of_pos_left _ (by decide),le_rfl⟩

theorem duplicate_entry (F : Frame j) (z : GeneratorCoset F.Fiber) :
    F.Entry (F.originalFrame z) :=
  ⟨(F.paired_top _ F.bundled_start z).le,le_rfl,F.paired_maxLog _ F.bundled_start z,
    F.original_mass_le z,F.original_potential z⟩

theorem Entry.row_edge {v : Internal d} (u : R.Entry F) (ord : ExceptionalOrder.{0} d a)
    (H : Frame v) (he : H.Exact) (hc : v.Compact) (ht : H.topLog ≤ F.topLog)
    (hd : H.degree = F.degree) (hl : H.maxLog ≤ F.maxLog)
    (hm : 0 < H.taskMass) (hp : H.taskPotential + 1/64 ≤ F.taskPotential)
    (hs : H.taskMass ≤ 20480*F.activeMass true)
    (hv : v.degree = F.degree + F.markCount true) :
    R.OrdinaryEdge H a where
  exact _ := he
  compact := hc
  top := ht.trans u.top
  degree := hd.le.trans u.degree
  localOrder := hl.trans u.order
  positive := hm
  step := ⟨H.potential_nonneg,
    (show H.taskPotential + 1/2^15 ≤ R.taskPotential from
      (add_le_add le_rfl (by norm_num : (1:ℝ)/2^15 ≤ 1/64)).trans (hp.trans u.potential))⟩
  mass := by
    apply hs.trans
    apply (Nat.mul_le_mul_left _ ((F.active_mass true).trans u.mass)).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  domain := Or.inr (by
    rw [hv]
    apply Nat.add_le_add u.degree
    apply (F.marks_mass true ord).trans
    exact (Nat.mul_le_mul_left _ ((F.active_mass true).trans u.mass)).trans_eq (mul_left_comm _ _ _))

namespace RowSource

variable (x : F.RowSource) (C : (x.presented true).Common)
    (T : C.presented.Cuts) (A B : GeneratorCoset C.group)
    (ord : ExceptionalOrder.{0} d a)

theorem meeting_mass (models : GI.CFSG.Factors) (h : x.Contains true) :
    (T.frame A B).taskMass ≤ 20480*F.activeMass true :=
  (C.total T A B).trans (x.sum_rows true h fun i => x.classified_size models true i h)

theorem meeting_order : (T.frame A B).maxLog ≤ F.maxLog :=
  C.order T A B (x.row_log true)

theorem meeting_top : (T.frame A B).topLog ≤ F.topLog :=
  (C.top T A B).trans x.top_order

include ord in
theorem meeting_size :
    (T.request A B).measure ≤ (Stage.ticketMeasure a).eval (Scales.mk d).P j.measure := by
  let W := (Stage.degreePower a).eval (Scales.mk d).P j.measure
  have hw : 2 ≤ W := (by decide : 2 ≤ 16).trans (j.min_measure.trans (Stage.measure_le a))
  have hm : F.degree ≤ W := F.degree_le.trans (j.degree_le_measure.trans (Stage.measure_le a))
  have hn : F.markCount true ≤ W := Stage.mark_le ord
  have hl : F.degree + F.markCount true + 2 ≤ W^3 :=
    Tables.Size.plus hw (Tables.Size.plus hw (Tables.Size.one hm) (Tables.Size.one hn))
      (Tables.Size.one hw)
  rw [Stage.ticketMeasure,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact (T.request_size A B).trans ((Nat.pow_le_pow_left hl 5).trans_eq (pow_mul W 3 5).symm)

include ord in
theorem meeting_edge (models : GI.CFSG.Factors) (h : x.Contains true)
    (hp : T.Cheap F.taskPotential) (u : R.Entry F) (hm : 0 < (T.frame A B).taskMass) :
    R.OrdinaryEdge (T.frame A B) a :=
  u.row_edge ord (T.frame A B) (T.frame_exact A B) (T.request_compact A B)
    (x.meeting_top C T A B) rfl (x.meeting_order C T A B) hm (T.frame_drop A B hp hm)
    (x.meeting_mass C T A B models h) rfl

end RowSource

end GI.Faithful.Ordinary.Frame
