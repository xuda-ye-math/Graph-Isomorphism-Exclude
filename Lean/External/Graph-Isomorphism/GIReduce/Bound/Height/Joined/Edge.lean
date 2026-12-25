module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Height.Joined.Stage
public import GIReduce.Bound.Height.Supported.Duplicate
public import GIReduce.Bound.Ordinary.Enlarge.Dispatch.Scope

@[expose] public section

/-!
# Recursive edges for both late restorations

An unfinished restoration is a smaller ordinary instance. The two
copies of the parent cover give the same bound on the child degree.
A separate size estimate also covers terminal queries of zero mass.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j}

namespace Stage

variable (s : F.Stage true) (w : GeneratorCoset (j.cover.group × j.cover.group))
    (J : s.Joined w) (ord : ExceptionalOrder.{0} d a)

theorem joined_top (t : J.Ticket) : t.frame.topLog ≤ F.topLog :=
  t.top.le.trans (s.source w).top_order

include ord in
theorem joined_size (t : J.Ticket) :
    t.job.measure ≤ (ticketMeasure a).eval (Scales.mk d).P j.measure := by
  let W := (degreePower a).eval (Scales.mk d).P j.measure
  have hw : 2 ≤ W := (by decide : 2 ≤ 16).trans (j.min_measure.trans (measure_le a))
  have hm : F.degree ≤ W := F.degree_le.trans (j.degree_le_measure.trans (measure_le a))
  have hn : F.markCount true ≤ W := mark_le ord
  have hl : F.degree + F.markCount true + 2 ≤ W^3 :=
    Tables.Size.plus hw (Tables.Size.plus hw (Tables.Size.one hm) (Tables.Size.one hn))
      (Tables.Size.one hw)
  rw [ticketMeasure,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact t.size.trans ((Nat.pow_le_pow_left hl 5).trans_eq (pow_mul W 3 5).symm)

include ord in
theorem joined_edge (models : GI.CFSG.Factors) (t : J.Ticket)
    (hm : 0 < t.frame.taskMass) : F.OrdinaryEdge t.frame a := by
  cases t with
  | first z =>
    exact (s.source w).late_edge (s.left w) J.first
      (z.project (MonoidHom.fst (s.left w).projection.hull (s.right w).projection.hull))
      models (s.contains w) ord hm
  | second z =>
    exact (s.source w).late_edge (s.right w) J.second
      (z.project (MonoidHom.snd (s.left w).projection.hull (s.right w).projection.hull))
      models (s.contains w) ord hm

end Stage

theorem copy_joined_edge (F : Frame j) (v : GeneratorCoset F.Fiber)
    (s : (F.originalFrame v).Stage true)
    (w : GeneratorCoset ((F.originalPair v).cover.group × (F.originalPair v).cover.group))
    (J : s.Joined w) (ord : ExceptionalOrder.{0} d a) (models : GI.CFSG.Factors)
    (t : J.Ticket) (hm : 0 < t.frame.taskMass) : F.OrdinaryEdge t.frame a := by
  cases t with
  | first z =>
    exact F.copy_late_edge v (s.source w) (s.left w) J.first
      (z.project (MonoidHom.fst (s.left w).projection.hull (s.right w).projection.hull))
      models (s.contains w) ord hm
  | second z =>
    exact F.copy_late_edge v (s.source w) (s.right w) J.second
      (z.project (MonoidHom.snd (s.left w).projection.hull (s.right w).projection.hull))
      models (s.contains w) ord hm

end GI.Faithful.Ordinary.Frame
