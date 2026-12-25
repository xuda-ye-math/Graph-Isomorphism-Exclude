module

public import GITheory.Abelian.Heavy.Unique
public import GITheory.Bound.Diagonal.Minimal

@[expose] public section

/-!
# The coordinate action in a preliminary task

We represent conjugation on a perfect normal subgroup by the quotient
by its centralizer. This avoids choosing coordinates on a simple power.
The strict test separates the mass of that action from every residual
quotient, including residual quotients from other isomorphic rows.
-/

namespace GI.Abelian.Preliminary.Direct

open GI.Height Subgroup Function

variable {K L : Type} [Group K] [Group L]
    (E : Subgroup K) [E.Normal] (F : Subgroup L) [F.Normal]

abbrev Action := K ⧸ centralizer (E : Set K)

abbrev action : K →* Action E := QuotientGroup.mk' _

theorem central_iff (x : K) : action E x = 1 ↔ x ∈ centralizer (E : Set K) :=
  QuotientGroup.eq_one_iff x

theorem action_surjective : Surjective (action E) := QuotientGroup.mk'_surjective _

variable {E F} [Finite K] [Finite L]

theorem transport (h : Heavy.Accept E) (k : Heavy.Accept F) (e : K ≃* L) :
    (centralizer (E : Set K)).map e.toMonoidHom = centralizer (F : Set L) := by
  have le {A B : Type} [Group A] [Group B] (U : Subgroup A) (V : Subgroup B)
      (f : A ≃* B) (hm : U.map f.toMonoidHom = V) :
      (centralizer (U : Set A)).map f.toMonoidHom ≤ centralizer (V : Set B) := by
    subst V
    exact map_centralizer_le_centralizer_image _ _
  refine le_antisymm (le E F e (h.transport k e)) ?_
  intro x hx
  exact ⟨e.symm x,le F E e.symm (k.transport h e.symm) (mem_map_of_mem _ hx),
    e.apply_symm_apply x⟩

theorem same (h : Heavy.Accept E) (k : Heavy.Accept F) (e : K ≃* L) :
    mass (Action E) = mass (Action F) :=
  mass.congr (QuotientGroup.congr _ _ e (transport h k e))

theorem smaller (h : Heavy.Accept E) (k : Heavy.Accept F) (e : K ≃* L) :
    mass (K ⧸ E) < mass (Action F) := by
  rw [← same h k e]
  refine h.dominates.trans_le (Heavy.center_quotient_le ((action E).comp E.subtype) ?_)
  intro x hx
  exact mem_center_iff.mpr fun y => Subtype.ext
    (mem_centralizer_iff.mp ((central_iff E x.val).mp hx) _ y.property)

end GI.Abelian.Preliminary.Direct
