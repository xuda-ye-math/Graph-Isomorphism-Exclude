module

public import GIReduce.Bound.Ordinary.Enlarge.Focus.Split

@[expose] public section

/-!
# Restricting a root tag while retaining its original top

Read the old top and the root letters through the same sifted
section. If there are fewer ambient points than root letters, the
entire original tag fits in the local allowance.
-/

namespace GI.Faithful.Linked.Input.MovingRows

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

variable {G Q : Type} [Group G] [Group Q] {d m s k n a l : ℕ} {t : Input d m s k n G Q}
    (C : t.MovingRows a) (i : Fin k) (z : GeneratorCoset (t.S.isotropy i))

def original := t.S.top.comp (t.S.inclusion i (t.groupAt i z))

theorem tag_kernel (g : t.groupAt i z) :
    CompactRows.tagMap t i z g = 1 ↔
      t.numbered.action (original i z g) = 1 ∧ C.action i g.val = 1 := by
  rw [CompactRows.tagMap,t.S.tags_ker,C.silent,← map_one t.numbered.action,
    t.numbered.injective.eq_iff]
  rfl

def tagFit (hp : GammaHat d t.S.points.toPerm.range) :
    Fit (t.markedNumber i z hp) a Q :=
  if h : C.degree i ≤ s+n then
    descend _ (CompactRows.tagMap t i z) (CompactRows.tagLifts t i z).pick
      (CompactRows.rightInverse i z) (t.numbered.action.comp (original i z))
      ((C.action i).comp (t.groupAt i z).subtype) (C.tag_kernel i z)
      (Nat.le_add_right _ _) h ((C.small i).trans (Nat.mul_le_mul_right _ (by decide)))
      (image_bound t.numbered _)
  else
    ⟨Split.allLocal _ (t.tagAction i z) (t.tagAction_injective i z) le_rfl,
      (Nat.le_of_not_ge h).trans ((C.small i).trans (Nat.mul_le_mul_right _ (by decide))),
      (Split.allLocal_log _ _ _ _).le.trans (Nat.zero_le _)⟩

variable (A : Parts t.S.rows (Fin l)) (u : ℕ) (p : Fin l)

theorem two_rows (L : Linkage (S := t.S) A t.source) (hz : t.screen A i u z = true)
    (g : t.groupAt i z) (h : original i z g = 1)
    (hr : C.action i g.val = 1)
    (hsample : t.S.labels.act (CompactRows.sample A i u p) g.val.val =
      CompactRows.sample A i u p)
    (hp : C.action (CompactRows.sample A i u p) ⟨g.val.val,hsample⟩ = 1) :
    ∀ x ∈ (A.stage t.S i u (t.groupAt i z)).fiber p, t.S.points.act x g.val.val = x := by
  change t.S.top g.val.val = 1 at h
  have hf := (C.silent i _).mp hr
  have hs := (L.trivial (CompactRows.sample A i u p) _ h).mpr
    ((C.silent _ ⟨g.val.val,hsample⟩).mp hp)
    _ (A.owner_meets (A.ball i u) _)
  have h0 := L.silent_ball i u h hf
    (A.preserved t.S i u t.source ((t.screen_iff A i u z).mp hz).2 g hf)
  rintro x ⟨j,hj,he,hx⟩
  apply (L.trivial j _ h).mp _ x hx
  intro q hq
  rcases A.old_or_owner hj hq with hq' | hq'
  · exact h0 q hq'
  rw [hq',he,← CompactRows.owns A i u p j hj he]
  exact hs

end GI.Faithful.Linked.Input.MovingRows
