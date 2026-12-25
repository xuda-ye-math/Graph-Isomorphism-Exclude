module

public import GITheory.Abelian.Types.Kernels
public import GITheory.Abelian.Types.Table
public import GITheory.Vector.Affine.Translations

@[expose] public section

/-!
# Every type sees a nontrivial active kernel

Trivial action on one label implies trivial action on every label by
conjugacy. The full action is then trivial by separation of the columns.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

variable [Finite V] [H.Normal]

theorem active_image (hs : ρ.Simple) (ha : ¬ Kills ρ H) (a : Index ρ H) :
    Nontrivial (image a) := by
  by_contra h
  have := not_nontrivial_iff_subsingleton.mp h
  apply ha
  intro g hg v
  apply separate (H := H) (ρ := ρ)
  intro b
  obtain ⟨e⟩ := image_iso hs b a
  have hb : (component b).left.rangeRestrict ⟨g,hg⟩ = 1 :=
    e.injective (Subsingleton.elim _ _)
  have hk : (⟨g,hg⟩ : H) ∈ (component b).left.ker := congrArg Subtype.val hb
  have he := column_move b g v
  rw [fixes b hg] at he
  exact he.trans ((restrict_kernel _ _).mp hk _ (column b v).property)

end GI.Abelian.Types
