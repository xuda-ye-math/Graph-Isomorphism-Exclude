module

public import GITheory.Abelian.Types.Copied
public import GITheory.Abelian.Types.CopySize
public import GITheory.Group.Maps.Actions

@[expose] public section

/-!
# The permutation cover on copied local domains

Use the old top action and the action on the disjoint copies of supporting
points. Its image surjects onto the enlarged group. Equality in the
permutation image suffices for agreement on every vector.
-/

namespace GI.Abelian.Types.Layer

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V M I X : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup M] [Module F M]
    {ρ : LinearRight F G V} {σ : LinearRight F G M} {H : Subgroup G}
    (L : Layer σ ρ H I)

namespace LocalPoints

variable {L} {Q : Type*} [Group Q] [H.Normal] [Finite V]
    (D : L.LocalPoints X) (p : Projection H Q) (hs : Semisimple ρ H)

variable {T : Type*} (u : Q →* Equiv.Perm T)

def parallel : RightAction (p.synchronized ρ) (T ⊕ D.Carrier) :=
  (RightAction.ofPerm (u.comp (p.outer ρ))).sum (D.copied p hs)

abbrev present := (D.parallel p hs u).toPerm

variable (hu : Function.Injective u)

include hu in
theorem present_ker (z : p.synchronized ρ) :
    z ∈ (D.present p hs u).ker ↔ p.outer ρ z = 1 ∧ ∀ x, (D.copied p hs).act x z = x := by
  rw [present,RightAction.ker_iff_fixed]
  constructor
  · intro h
    have he : ∀ x, (RightAction.ofPerm (u.comp (p.outer ρ))).act x z = x :=
      fun x => Sum.inl.inj (h (.inl x))
    rw [← RightAction.ker_iff_fixed,RightAction.toPerm_ofPerm,
      MonoidHom.mem_ker,MonoidHom.comp_apply] at he
    exact ⟨hu (he.trans (map_one u).symm),fun x => Sum.inr.inj (h (.inr x))⟩
  · rintro ⟨ht,hx⟩ (t|x)
    · rw [parallel,RightAction.sum_inl,RightAction.ofPerm_act,MonoidHom.comp_apply,ht,
        map_one,inv_one,Equiv.Perm.one_apply]
    · rw [parallel,RightAction.sum_inr,hx]

variable [Finite I] [Fintype (Index ρ H)]

include hu in
theorem kills_denotation : (D.present p hs u).ker ≤ (p.denote ρ).ker := by
  intro z hz
  obtain ⟨ht,hf⟩ := (D.present_ker p hs u hu z).mp hz
  exact (p.denote_kernel ρ z).mpr
    ⟨ht,fun a => D.pointwise_condition p hs z ht a (fun _ => hf _)⟩

include hu in
theorem permutation_cover :
    ∃ f : (D.present p hs u).range →* p.enlarged ρ, Function.Surjective f ∧
      ∀ z, f ((D.present p hs u).rangeRestrict z) = p.denote ρ z :=
  Simple.descend_range _ _ (p.denote_onto ρ) (D.kills_denotation p hs u hu)

include hu in
theorem same_image {z w : p.synchronized ρ}
    (he : D.present p hs u z = D.present p hs u w) : p.denote ρ z = p.denote ρ w := by
  obtain ⟨f,_,hf⟩ := D.permutation_cover p hs u hu
  rw [← hf,← hf w]
  exact congrArg f (Subtype.ext he)

end LocalPoints

end GI.Abelian.Types.Layer
