module

public import GITheory.Position.Algebra.Cover

@[expose] public section

/-!
# Label actions and additive separation

Conjugation permutes the primitive central idempotents. Its action on
labels descends along the cover. A nonzero matrix entry between two labels
must already be nonzero for one generator of the additive span.
-/

namespace GI.Position.LiftCover

open FiniteAlgebra

variable {E S R : Type*} [Group E] [Group S] [Ring R] (M : LiftCover E S R)

def perm : E →* Equiv.Perm (Label M.B) where
  toFun g := labelPerm (M.auto g)
  map_one' := by
    apply Equiv.ext
    intro b
    exact Subtype.ext (M.conjugate_one b.val)
  map_mul' g h := by
    apply Equiv.ext
    intro b
    exact Subtype.ext (M.conjugate_mul g h b.val)

theorem central (z : Label M.B) {x : R} (h : x ∈ M.B) :
    (z.val : R) * x = x * (z.val : R) :=
  congrArg Subtype.val (z.property.2.1 ⟨x,h⟩)

theorem descends : M.q.ker ≤ M.perm.ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro b
  apply Subtype.ext
  apply Subtype.ext
  change (M.conjugate g b.val : R) = (b.val : R)
  rw [conjugate_def, ← M.central b (M.kernel g hg), M.right_cancel]

theorem action :
    ∃ ρ : RightAction S (Label M.B), ∀ (z : Label M.B) (g : E),
      (ρ.act z (M.q g)).val = M.conjugate g⁻¹ z.val := by
  obtain ⟨p,hp⟩ := Simple.descend M.q M.onto M.perm M.descends
  refine ⟨RightAction.ofPerm p,fun z g => ?_⟩
  rw [RightAction.ofPerm_act, hp, ← map_inv]
  rfl

variable (ρ : RightAction S (Label M.B))
  (hρ : ∀ (z : Label M.B) (g : E), (ρ.act z (M.q g)).val = M.conjugate g⁻¹ z.val)

include hρ

theorem cross_zero (b c : Label M.B) {L : Subgroup S}
    (hn : ∀ t ∈ L, ρ.act b t ≠ c) {x : R} (hx : x ∈ M.span L) :
    (b.val : R) * x * (c.val : R) = 0 := by
  refine M.span_induction (p := fun y => (b.val : R) * y * (c.val : R) = 0)
    ?_ (by simp) ?_ ?_ hx
  · intro g hg a
    have hz : ((ρ.act b (M.q g)).val : R) * (c.val : R) = 0 :=
      congrArg Subtype.val (label_mul_eq_zero (hn _ hg))
    rw [← mul_assoc, M.slide, ← hρ, mul_assoc, mul_assoc,
      ← M.central c a.property, ← mul_assoc _ (c.val : R), hz, zero_mul, mul_zero]
  · intro x y h k
    rw [mul_add, add_mul, h, k, add_zero]
  · intro x h
    rw [mul_neg, neg_mul, h, neg_zero]

theorem label_orbit (b : Label M.B) {L : Subgroup S} {g : E}
    (hg : M.act g ∈ M.span L) : ∃ t ∈ L, ρ.act b (M.q g) = ρ.act b t := by
  by_contra! hn
  have hz := M.cross_zero ρ hρ b (ρ.act b (M.q g)) (fun t ht => (hn t ht).symm) hg
  have hi : (↑(ρ.act b (M.q g)).val : R) * (↑(ρ.act b (M.q g)).val : R) =
      (↑(ρ.act b (M.q g)).val : R) :=
    congrArg Subtype.val (ρ.act b (M.q g)).property.1.eq
  rw [M.slide, ← hρ, mul_assoc, hi, hρ, ← M.slide] at hz
  apply b.property.2.2.1
  apply Subtype.ext
  change (b.val : R) = 0
  rw [← M.right_cancel g (b.val : R), hz, zero_mul]

end GI.Position.LiftCover
