module

public import GIReduce.Bound.Height.AlignedTables.Classes

@[expose] public section

/-!
# Independent patches for the panel of selected classes

Patching on the coarsened owner leaves all original rows outside
the class fixed. Passing to active names preserves those fixed points.
-/

namespace GI.Faithful.Linked.Presented.Classes

open GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] [DecidableEq G]
    {d m s k n : ℕ} {x : Presented d m s k n G Q} {Φ : ℝ}
    {S : Schedule x.P Φ} (D : Classes S)

theorem silent_of_fixes (g : D.joined.P.hull) (i : Fin k)
    (h : ∀ p, x.P.owner p = i → D.joined.P.value g p = p) :
    D.panel.Silent i g := by
  intro p hp
  change D.cuts.action (D.includeHull g) p = p
  by_cases ha : D.cuts.window.active p
  · have ha' := (D.cuts.active_iff p).mp ha
    have he := D.cuts.action_name (D.includeHull g) p
    rw [show x.P.value (D.includeHull g) p = p from h p hp, ha'] at he
    exact he
  exact D.cuts.unused _ _ ha

theorem complete : D.panel.Complete := by
  intro i g hg
  let P := D.joined.P
  let y : P.read.ker := ⟨g,hg⟩
  let w := P.patch (D.labels.name i) y
  refine ⟨w.val,w.property,D.silent_of_fixes _ _ ?_,?_⟩
  · intro p hp
    have hq : P.owner ((P.value w.val)⁻¹ p) = D.labels.name i := by
      have h := P.value_moves w.val⁻¹ p
      rw [map_inv,map_inv,show P.read w.val = 1 from w.property,inv_one,map_one] at h
      exact h.trans (congrArg D.labels.name hp)
    change P.value (g * w.val⁻¹) p = p
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,← P.patch_inside (D.labels.name i) y hq]
    exact (P.value w.val).apply_symm_apply p
  intro j hj
  apply D.silent_of_fixes
  intro p hp
  apply P.patch_outside (D.labels.name i) y
  intro he
  exact hj (D.same _ _ ((D.together j i).mp ((congrArg D.labels.name hp).symm.trans he)))

end GI.Faithful.Linked.Presented.Classes
