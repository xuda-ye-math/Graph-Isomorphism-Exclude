module

public import Isomorphism.SingleExponential.Chief.Mixed.Issued
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Visit.Bounds

@[expose] public section

/-!
# Physical invariants along every executed edge
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

open Formula Image GI.RAM.ShortRead
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.Auxiliary.SingleExponential MulOpposite

structure Valid (aux : Solver) (j : Job) : Prop where
  chosen : @Eq (GI.Auxiliary.Solver.{0,0} (ZMod j.B.p)) j.aux (aux j.B.p)
  tracked : j.tracked
  degree : j.A.W.D = j.B.s
  regular : Anchored j.N.R.domain
  faithful : Span.Faithful j.x
  genuine : Mail.Genuine j.x
  order : Order.HasOrder j.x.a

variable {aux : Solver} {j k : Job}

namespace Job



variable (j : Job) (i : j.Index) (q : j.N.Vector j.z.p i) (v : j.N.Valid j.z.p i q)
    (a : j.N.Coefficients j.z.p i q)

theorem child_faithful : Span.Faithful (j.below i q v a).x := by
  intro b c h
  apply unop_injective
  apply Subtype.ext
  apply unop_injective
  apply LinearMap.ext
  intro y
  exact DFunLike.congr_fun h y



end Job

namespace Valid

variable (h : Valid aux j)
include h

theorem good : j.x.a.Good := by
  refine ⟨j.z.size.trans_eq h.degree,?_⟩
  change Local.Policy.Valid j.B.policy j.N
  rw [j.policy]
  exact (show j.A.Good j.N from ⟨j.z.size,j.z.widths,j.z.T,h.tracked⟩)

theorem child (hk : k ∈ j.children) : Valid aux k ∧ k.reserve = j.reserve := by
  obtain ⟨i,q,v,a,rfl,r⟩ := j.edge hk
  exact ⟨⟨h.chosen,j.A.child_matches j.z h.tracked j.z.p i q v a,h.degree,
    Anchored.child j.N.R h.regular j.z.p i,j.child_faithful i q v a,
    j.child_genuine i q v a r h.genuine,h.order⟩,rfl⟩

theorem reached (v : (machine Job.packet).Visit j k) : Valid aux k ∧ k.reserve = j.reserve := by
  induction v with
  | root => exact ⟨h,rfl⟩
  | child _ edge ih =>
    simp only [machine] at edge
    obtain ⟨valid,eq⟩ := ih.1.child edge
    exact ⟨valid,eq.trans ih.2⟩

end Valid

theorem lengths (v : (machine Job.packet).Visit j k) :
    k.N.R.ambient.length ≤ j.N.R.ambient.length + k.B.b * k.B.b ∧
    k.N.R.actual.length ≤ j.N.R.actual.length + k.B.b * k.B.b := by
  cases v with
  | root => exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  | @child a _ _ step =>
    simp only [machine] at step
    obtain ⟨i,q,h,b,rfl,_⟩ := a.edge (k := k) step
    have p : Nat.card a.B.P = a.B.b := (Nat.card_congr a.B.v).trans (Nat.card_fin _)
    have l := a.N.R.child_lengths a.z.p i
    rw [p] at l
    exact ⟨l.1.trans (Nat.le_add_left _ _),l.2.trans (Nat.le_add_left _ _)⟩

theorem small (h : j.tracked) (k : Job) (v : (machine Job.packet).Visit j k) :
    k.packet.length ≤ Mail.limit (Cut.envelope j.x) := by
  obtain ⟨_,e,hd,hn,hc⟩ := inherited h v
  obtain ⟨ha,hg⟩ := lengths v
  rw [congrArg Prime.Base.b e] at ha hg
  change _ ≤ Mail.limit (j.B.p + j.N.n + (j.N.m + j.N.n * j.N.n) + j.N.degree + j.B.b +
    (j.N.R.ambient.length + j.B.b * j.B.b) + (j.N.R.actual.length + j.B.b * j.B.b))
  apply Mail.bound k.x
  · change k.B.p ≤ _
    rw [e]; omega
  · exact hn.trans (by omega)
  · exact hc.trans (by omega)
  · exact hd.trans (by omega)
  · change k.B.b ≤ _
    rw [e]; omega
  · exact ha.trans (by omega)
  · exact hg.trans (by omega)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential
