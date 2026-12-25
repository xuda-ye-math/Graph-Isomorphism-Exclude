module

public import GITheory.Bound.Linked.Advance

@[expose] public section

/-!
# A source-side check on intermediate generators

The root stabilizer transports the current ball to itself. Thus a
list of generators preserving the source there generates a subgroup
with this property. The condition can be tested without knowing
whether an earlier answer was complete.
-/

namespace GI.Faithful.Linked.Parts

variable {G Q I X P C : Type*} [Group G] [Group Q] [DecidableEq P] [Fintype I]
    (S : System G Q I X) (A : Parts S.rows P) (i : I) (r : ℕ) (a b : X → C)

theorem within (g : S.isotropy i) {j : I} (hj : j ∈ A.ball i r) :
    S.rows.act j (S.top g.val) ∈ A.ball i r := by
  have hi : S.rows.act i (S.top g.val) = i := g.property
  have he := (A.ball_move _ _ _ (S.top g.val)).mpr hj
  rwa [hi] at he

def stabilizer : Subgroup (S.isotropy i) where
  carrier := A.rooted S i r a a
  one_mem' := by
    intro _ _ _ x _
    rw [Subgroup.coe_one,S.points.act_one]
  mul_mem' := by
    intro g h hg hh hn j hj x hx
    rw [Subgroup.coe_mul,S.points.act_mul,hg hn j hj x hx]
    exact hh hn _ (A.within S i r g hj) _ (S.moves _ _ _ hx)
  inv_mem' := by
    intro g hg hn j hj x hx
    have he := hg hn _ (A.within S i r g⁻¹ hj) _ (S.moves _ _ _ hx)
    rw [Subgroup.coe_inv,S.points.inv_act] at he
    exact he.symm

theorem stabilizes {z : GeneratorCoset (S.isotropy i)} (hz : z.solutions = A.rooted S i r a b) :
    listGroup z.generators ≤ A.stabilizer S i r a := by
  have hr : z.rep ∈ A.rooted S i r a b := hz ▸
    (show z.rep ∈ z.solutions from mem_rightSet_self _ _)
  intro g hg hn j hj x hx
  have hm : g * z.rep ∈ z.solutions := (mul_mem_rightSet _ _ _).mpr hg
  rw [hz] at hm
  have he := hm hn j hj x hx
  rw [Subgroup.coe_mul,S.points.act_mul] at he
  exact he.trans (hr hn _ (A.within S i r g hj) _ (S.moves _ _ _ hx)).symm

theorem preserved {H : Subgroup (S.isotropy i)} (hs : H ≤ A.stabilizer S i r a)
    (g : H) (hf : ∀ x ∈ S.fiber i, S.points.act x g.val.val = x) :
    ∀ j ∈ A.ball i r, S.holds a a j g.val.val := by
  by_cases h : r = 0
  · intro j hj x hx
    rw [h,ball,Finset.mem_singleton] at hj
    subst j
    exact congrArg a (hf x hx).symm
  exact hs g.property h

end GI.Faithful.Linked.Parts
