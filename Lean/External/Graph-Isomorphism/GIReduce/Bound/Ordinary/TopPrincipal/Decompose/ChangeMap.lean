module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SplitUniform
public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Coordinates

@[expose] public section

/-!
# Extending a chosen matrix representation

Work in the standard coordinates over the larger field. The action
on extended old operators determines the entire matrix algebra.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module GI.Vector.Affine.Frame
open scoped TensorProduct

variable {K U : Type} [Field K] [AddCommGroup U] [Module K U] [Module.Finite K U]
    [Nontrivial U] (E : Type) [Field E] [Algebra K E]

theorem extended_end :
    Algebra.adjoin E (Set.range fun x : End K U => x.baseChange E) = ⊤ := by
  let n := finrank K U
  have : NeZero n := ⟨finrank_pos.ne'⟩
  let e : Matrix (Fin n) (Fin n) K ≃ₐ[K] End K U := Matrix.toLinAlgEquiv'.trans
    (LinearEquiv.conjAlgEquiv K (finBasis K U).equivFun.symm)
  have h : e.toAlgHom.range = Algebra.adjoin K (Set.range (id : End K U → End K U)) := by
    rw [Set.range_id,Algebra.adjoin_univ]
    exact (AlgHom.range_eq_top _).mpr e.surjective
  obtain ⟨g,hi,hr⟩ := SlotMatrix.extend E e.toAlgHom id h
  change Algebra.adjoin E (Set.range fun x => (id (α := End K U) x).baseChange E) = ⊤
  rw [← hr]
  apply Algebra.toSubmodule_eq_top.mp
  refine Submodule.eq_top_of_finrank_eq (K := E) (V := End E (E ⊗[K] U))
    (S := g.range.toSubmodule) ?_
  change finrank E (LinearMap.range g.toLinearMap) = _
  rw [LinearMap.finrank_range_of_inj (f := g.toLinearMap) hi,
    finrank_linearMap,finrank_linearMap,finrank_pi,Fintype.card_fin,finrank_baseChange]

variable {n : ℕ} (f : End K (Fin n → K) →ₐ[K] End K U)

theorem change_exists :
    ∃ g : End E (Fin n → E) →ₐ[E] End E (E ⊗[K] U),
      Function.Injective g ∧
      g.range = Algebra.adjoin E (Set.range fun A => (f A).baseChange E) ∧
      ∀ A : End K (Fin n → K), g ((Isotropic.e K E n).conj (A.baseChange E)) = (f A).baseChange E := by
  have : NeZero n := by
    refine ⟨fun h => ?_⟩
    have h0 : (1 : End K (Fin n → K)) = 0 := by
      apply LinearMap.ext
      intro v
      funext i
      have := i.isLt
      omega
    exact one_ne_zero (show (1 : End K U) = 0 from by rw [← map_one f,h0,map_zero])
  let a := f.comp Matrix.toLinAlgEquiv'.toAlgHom
  have ha : a.range = Algebra.adjoin K (Set.range f) := by
    have hr : a.range = f.range := by
      apply le_antisymm (AlgHom.range_comp_le_range _ _)
      rintro _ ⟨x,rfl⟩
      obtain ⟨m,rfl⟩ := Matrix.toLinAlgEquiv'.surjective x
      exact ⟨m,rfl⟩
    rw [hr]
    exact le_antisymm (fun _ h => Algebra.subset_adjoin h) (Algebra.adjoin_le fun _ h => h)
  obtain ⟨g,⟨hi,hr,hg⟩,_⟩ := SlotMatrix.extend_unique E a f ha
  refine ⟨g,hi,hr,fun A => ?_⟩
  rw [Isotropic.e_conj]
  have h := hg (LinearMap.toMatrix' A)
  change g _ = (f (Matrix.toLin' (LinearMap.toMatrix' A))).baseChange E at h
  rw [Matrix.toLin'_toMatrix'] at h
  exact h

def changeMap : End E (Fin n → E) →ₐ[E] End E (E ⊗[K] U) :=
  (change_exists E f).choose

theorem changeMap_injective : Function.Injective (changeMap E f) :=
  (change_exists E f).choose_spec.1

theorem changeMap_range :
    (changeMap E f).range = Algebra.adjoin E (Set.range fun A => (f A).baseChange E) :=
  (change_exists E f).choose_spec.2.1

theorem changeMap_apply (A : End K (Fin n → K)) :
    changeMap E f ((Isotropic.e K E n).conj (A.baseChange E)) = (f A).baseChange E :=
  (change_exists E f).choose_spec.2.2 A

end GI.Vector.Coordinates.Decompose
