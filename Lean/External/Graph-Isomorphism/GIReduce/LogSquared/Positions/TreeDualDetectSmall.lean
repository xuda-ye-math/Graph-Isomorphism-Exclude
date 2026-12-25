module

public import GIReduce.LogSquared.Positions.TreeDualDetectTest

@[expose] public section

/-! # A recognized cover vanishes in every quotient with small simple sections -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
open Function Subgroup GI.RadicalFree GI.LogSquared.Models
open scoped _root_.Classical
variable {G H : Type} [Group G] [Group H] {b : ℕ}

namespace Large
variable [Finite G] (u : Large b G)
include u

theorem outside : ¬ Small b G := by
  have _ := u.simple
  have _ := u.perfect
  exact fun h => u.size.not_ge (h (Central G)
    (IsSection.of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)))

theorem killed (q : G →* H) (h : Small b H) : q.ker = ⊤ := by
  apply (u.alternative q.ker).resolve_left
  intro e
  have _ : Group.IsSolvable q.ker := Group.isSolvable_of_comm
    (fun x y => Subtype.ext (mem_center_iff.mp (e y.property) x.val))
  exact u.outside (Small.extension q Small.of_solvable h)

omit u in
theorem inside {D : Subgroup G} (s : Large b D) {E : Subgroup G} [E.Normal]
    (h : Small b (G ⧸ E)) : D ≤ E := by
  let f := (QuotientGroup.mk' E).comp D.subtype
  intro x hx
  have hs : (⟨x,hx⟩ : D) ∈ f.ker := (s.killed f h).ge (mem_top _)
  exact (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp hs)

theorem full : Group.IsPerfect G := by
  have _ := u.simple
  have _ := u.perfect
  let f := QuotientGroup.mk' (center G)
  have eq : (commutator G).map f = ⊤ := by
    rw [commutator_def,map_commutator,map_top_of_surjective _ (QuotientGroup.mk'_surjective _),
      ← commutator_def, Group.IsPerfect.commutator_eq_top]
  refine ⟨(u.alternative (commutator G)).resolve_left ?_⟩
  intro le
  have k : commutator G ≤ f.ker := le.trans (QuotientGroup.ker_mk' _).ge
  exact top_ne_bot (eq.symm.trans ((Subgroup.map_eq_bot_iff _).mpr k))

end Large

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
end
