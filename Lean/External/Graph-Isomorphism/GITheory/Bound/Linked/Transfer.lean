module

public import GITheory.Bound.Linked.GroupRows

@[expose] public section

/-!
# Returning a rooted answer along a row transporter

The search works in the source row stabilizer. Shift the target by
the chosen transporter and multiply the answer on the right by that
same element. This recovers all solutions with the prescribed root
image.
-/

namespace GI.Faithful.Linked.Parts

variable {G Q I X P C : Type*} [Group G] [Group Q] [DecidableEq P] [Fintype I]
    (S : System G Q I X) (A : Parts S.rows P) (i j : I) (a b : X → C)

theorem branch_image {z : G} (hz : S.labels.act i z = j) (g : G) :
    g ∈ A.branch S i a b j ↔ ∃ u : S.isotropy i,
      u ∈ A.rooted S i (Fintype.card I) a (fun x => b (S.points.act x z)) ∧
        u.val = g*z⁻¹ := by
  constructor
  · rintro ⟨hg,h⟩
    have hi : g*z⁻¹ ∈ S.isotropy i := by
      rw [RightAction.mem_stabilizer,S.labels.act_mul,hg,← hz,S.labels.act_inv]
    refine ⟨⟨_,hi⟩,?_,rfl⟩
    intro _ l hl x hx
    change a x = b (S.points.act (S.points.act x (g*z⁻¹)) z)
    rw [← S.points.act_mul,inv_mul_cancel_right]
    exact h l hl x hx
  rintro ⟨u,hu,he⟩
  have hi : u.val*z = g := by rw [he,inv_mul_cancel_right]
  refine ⟨?_,?_⟩
  · rw [← hi,S.labels.act_mul,show S.labels.act i u.val = i from u.property,hz]
  intro l hl x hx
  rw [← hi,S.points.act_mul]
  exact hu (Fintype.card_pos_iff.mpr ⟨i⟩).ne' l hl x hx

end GI.Faithful.Linked.Parts
