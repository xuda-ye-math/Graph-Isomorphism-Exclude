module

public import GIReduce.Bound.Ordinary.Enlarge.Focus.Tags

@[expose] public section

/-!
# A second label for row comparisons

Give each original part a marked source row. Specifying the image
of the mark makes its stabilizer available. The expanded input is
used only to obtain transporters and solve individual entries.
-/

namespace GI.Faithful.Linked.Input

variable {G Q : Type} [Group G] [Group Q] {d m s k n l : ℕ} (t : Input d m s k n G Q)

structure Mark (t : Input d m s k n G Q) (l : ℕ) where
  action : RightAction Q (Fin l)
  sample : Fin k → Fin l

namespace Mark

variable {t} (M : t.Mark l)

def rows : RightAction Q (Fin (k*l)) where
  act y g := finProdFinEquiv (t.S.rows.act (finProdFinEquiv.symm y).1 g,
    M.action.act (finProdFinEquiv.symm y).2 g)
  act_one y := by simp only [RightAction.act_one,Prod.mk.eta,Equiv.apply_symm_apply]
  act_mul y g h := by simp only [RightAction.act_mul,Equiv.symm_apply_apply]

def expanded : Input d m s (k*l) n G Q where
  system := {
    top := t.S.top
    rows := M.rows
    points := t.S.points
    fiber := fun y => t.S.fiber (finProdFinEquiv.symm y).1
    moves := by
      intro g y x hx
      simp only [rows,Equiv.symm_apply_apply]
      exact t.S.moves g _ x hx }
  source := t.source
  target := t.target
  cover := t.cover
  faithful := t.faithful
  generators := t.generators
  generated := t.generated
  numbered := t.numbered
  onto := t.onto
  incidence y := t.incidence (finProdFinEquiv.symm y).1
  incidence_eq y := t.incidence_eq _

def index (i : Fin k) := finProdFinEquiv (i,M.sample i)

theorem action_iff (i j : Fin k) (q : Fin l) (g : G) :
    M.expanded.S.labels.act (M.index i) g = finProdFinEquiv (j,q) ↔
      t.S.labels.act i g = j ∧ M.action.act (M.sample i) (t.S.top g) = q := by
  change M.rows.act (M.index i) (t.S.top g) = finProdFinEquiv (j,q) ↔ _
  simp only [rows,index,Equiv.symm_apply_apply,finProdFinEquiv.injective.eq_iff,Prod.mk.injEq]
  rfl

theorem fixes_mark (i : Fin k) (g : M.expanded.S.isotropy (M.index i)) :
    M.action.act (M.sample i) (t.S.top g.val) = M.sample i :=
  ((M.action_iff i i (M.sample i) g.val).mp g.property).2

theorem fiber (i : Fin k) : M.expanded.S.fiber (M.index i) = t.S.fiber i := by
  change t.S.fiber (finProdFinEquiv.symm (finProdFinEquiv (i,M.sample i))).1 = _
  rw [Equiv.symm_apply_apply]

theorem entry (i j : Fin k) (q : Fin l) (g : G) :
    g ∈ M.expanded.cell (M.index i) (finProdFinEquiv (j,q)) ↔
      g ∈ t.cell i j ∧ M.action.act (M.sample i) (t.S.top g) = q := by
  change M.expanded.S.labels.act (M.index i) g = finProdFinEquiv (j,q) ∧
    (∀ x ∈ M.expanded.S.fiber (M.index i), t.source x = t.target (t.S.points.act x g)) ↔
    (t.S.labels.act i g = j ∧ ∀ x ∈ t.S.fiber i, t.source x = t.target (t.S.points.act x g)) ∧ _
  rw [M.action_iff,M.fiber]
  exact and_assoc.trans ((and_congr_right fun _ => and_comm).trans and_assoc.symm)

theorem width {b : ℕ} (hw : t.width ≤ b) (hl : k*(l+1) ≤ b) :
    M.expanded.width ≤ b := by
  obtain ⟨hm,hs,hk,hn,hg,hq⟩ := t.dimensions
  apply M.expanded.width_le (t.large.trans hw) (hm.trans hw) (hs.trans hw) _ (hn.trans hw)
    (hg.trans hw) (hq.trans hw)
  by_cases h : k = 0
  · simpa only [h,zero_mul] using (show 0+1 ≤ b by omega)
  rw [Nat.mul_add,Nat.mul_one] at hl
  omega

end Mark
end GI.Faithful.Linked.Input
