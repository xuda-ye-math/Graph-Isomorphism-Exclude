module

public import GITheory.Group.Height.Outer.Opposite.Action
public import GITheory.Group.Height.Outer.Opposite.Orbit
public import GITheory.Group.Height.Outer.Local

@[expose] public section

/-!
# Outer bounds from two local normalizers

The derived series maps into both local derived series. Once both
images are trivial the ordered pair stabilizer is trivial at the same
step, so the outer group costs at most the larger of the two bounds.
-/

namespace GI.Height.OuterBudget.Opposite

open GI.Simple Subgroup

variable {G : Type*} [Group G] {U V : Subgroup G} {i j : ℕ}

theorem trivial_image {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hb : Subgroup.derivedSeries B i = ⊥) (hij : i ≤ j) {a : A} (ha : a ∈ Subgroup.derivedSeries A j) :
    f a = 1 := by
  have h := Subgroup.map_derivedSeries_le_derivedSeries f i
  rw [hb] at h
  exact mem_bot.mp (h ⟨_,Subgroup.derivedSeries_antitone A hij ha,rfl⟩)

theorem pair_derived (gen : U ⊔ V = ⊤)
    (left : Subgroup.derivedSeries (localNormalizer U V) i = ⊥)
    (right : Subgroup.derivedSeries (localNormalizer V U) j = ⊥) :
    Subgroup.derivedSeries (pair U V) (max i j) = ⊥ := by
  apply bot_unique
  intro a ha
  apply mem_bot.mpr
  apply coordinates_injective gen
  rw [map_one]
  exact Prod.ext (trivial_image (projection U V) left (le_max_left i j) ha)
    (trivial_image ((projection V U).comp (exchange U V).toMonoidHom) right
      (le_max_right i j) ha)

theorem outer_derived (gen : U ⊔ V = ⊤)
    (norm : ∀ a : MulAut G, ∃ t : G, MulAut.conj t * a ∈ pair U V)
    (left : Subgroup.derivedSeries (localNormalizer U V) i = ⊥)
    (right : Subgroup.derivedSeries (localNormalizer V U) j = ⊥) :
    Subgroup.derivedSeries (Outer G) (max i j) = ⊥ :=
  derived norm (pair_derived gen left right)

theorem outer_solvable (gen : U ⊔ V = ⊤)
    (norm : ∀ a : MulAut G, ∃ t : G, MulAut.conj t * a ∈ pair U V)
    (left : Group.IsSolvable (localNormalizer U V))
    (right : Group.IsSolvable (localNormalizer V U)) : Group.IsSolvable (Outer G) := by
  obtain ⟨a,ha⟩ := (Group.isSolvable_def _).mp left
  obtain ⟨b,hb⟩ := (Group.isSolvable_def _).mp right
  exact (Group.isSolvable_def _).mpr ⟨max a b,outer_derived gen norm ha hb⟩

section Finite

variable {S : Type} [Group S] [Finite S] {A B : Subgroup S}

theorem fits (gen : A ⊔ B = ⊤)
    (norm : ∀ a : MulAut S, ∃ t : S, MulAut.conj t * a ∈ pair A B)
    (left : Subgroup.derivedSeries (localNormalizer A B) i = ⊥)
    (right : Subgroup.derivedSeries (localNormalizer B A) j = ⊥) : Fits S (max i j) :=
  Fits.of_derived (outer_derived gen norm left right)

theorem low (gen : A ⊔ B = ⊤)
    (norm : ∀ a : MulAut S, ∃ t : S, MulAut.conj t * a ∈ pair A B)
    (left : Group.IsSolvable (localNormalizer A B))
    (right : Group.IsSolvable (localNormalizer B A)) : Low S :=
  Low.of_solvable (outer_solvable gen norm left right)

theorem low_of_opposites {p : ℕ} [Fact p.Prime] (P Q : Sylow p S)
    (gen : P.toSubgroup ⊔ Q.toSubgroup = ⊤) (dis : Disjoint P.toSubgroup Q.toSubgroup)
    (orbit : ∀ R : Sylow p S, Disjoint P.toSubgroup R.toSubgroup →
      ∃ u ∈ P.toSubgroup, R.toSubgroup = turn Q.toSubgroup u)
    (left : Group.IsSolvable (localNormalizer P.toSubgroup Q.toSubgroup))
    (right : Group.IsSolvable (localNormalizer Q.toSubgroup P.toSubgroup)) : Low S :=
  low gen (normalize_disjoint P Q dis orbit) left right

end Finite
end GI.Height.OuterBudget.Opposite
