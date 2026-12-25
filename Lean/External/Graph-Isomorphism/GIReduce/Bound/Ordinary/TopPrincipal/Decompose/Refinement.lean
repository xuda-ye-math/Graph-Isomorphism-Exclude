module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.System

@[expose] public section

/-!
# Refining a fixed layer into permuted factors

A family may be split further on some layers. The remaining layers
retain their original representations. The index action is the
disjoint union of the permutations in the refined layers.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module GI.FiniteAlgebra
open scoped TensorProduct

variable {X G K U J B : Type} [Field K] [AddCommGroup U] [Module K U] [Group G]
    {ρ : LinearRight K G U} {n : X → ℕ}
    (S : System ρ 1 (fun i => Fin (n i) → K)) (p : J → X) (q : B → X)
    (Y : J → Type)

structure Refinement where
  inj : Function.Injective p
  keep : Function.Injective q
  disjoint : ∀ j b, p j ≠ q b
  cover : ∀ x, (∃ j, p j = x) ∨ ∃ b, q b = x
  τ : ∀ j, G →* Equiv.Perm (Y j)
  r : ∀ j, Y j → ℕ
  sub : ∀ j y, End K (Fin (r j y) → K) →ₐ[K] End K (Fin (n (p j)) → K)
  hi : ∀ j y, Function.Injective (sub j y)
  hc : ∀ j y z, y ≠ z → ∀ a b, Commute (sub j y a) (sub j z b)
  hn : ∀ j g y, (sub j (τ j g y)).range.map
    (LinearEquiv.conjAlgEquiv K (S.lift g (p j))).toAlgHom = (sub j y).range
  full : ∀ j, (⨆ y, (sub j y).range) = ⊤

namespace Refinement

variable {S p q Y} (R : Refinement S p q Y)

def perm : G →* Equiv.Perm ((Σ j, Y j) ⊕ B) :=
  (Equiv.Perm.sumCongrHom _ _).comp
    (((Equiv.Perm.sigmaCongrRightHom Y).comp (MonoidHom.pi R.τ)).prod 1)

def dim : ((Σ j, Y j) ⊕ B) → ℕ :=
  Sum.elim (fun a => R.r a.1 a.2) (fun b => n (q b))

def algebra : ∀ i, End K (Fin (R.dim i) → K) →ₐ[K] End K U
  | .inl ⟨j,y⟩ => (S.f (p j)).comp (R.sub j y)
  | .inr b => S.f (q b)

theorem injective (i : (Σ j, Y j) ⊕ B) : Function.Injective (R.algebra i) := by
  rcases i with (⟨j,y⟩|b)
  · exact (S.hi (p j)).comp (R.hi j y)
  exact S.hi (q b)

theorem commutes (i k : (Σ j, Y j) ⊕ B) (h : i ≠ k)
    (x : End K (Fin (R.dim i) → K)) (y : End K (Fin (R.dim k) → K)) :
    Commute (R.algebra i x) (R.algebra k y) := by
  rcases i with (⟨j,a⟩|b) <;> rcases k with (⟨l,c⟩|d)
  · by_cases hj : j = l
    · subst l
      exact (R.hc j a c (by rintro rfl; exact h rfl) x y).map (S.f (p j))
    exact S.hc _ _ (R.inj.ne hj) (R.sub j a x) (R.sub l c y)
  · exact S.hc _ _ (R.disjoint j d) (R.sub j a x) y
  · exact S.hc _ _ (R.disjoint l b).symm x (R.sub l c y)
  · exact S.hc _ _ (R.keep.ne (by rintro rfl; exact h rfl)) x y

theorem normalizes (g : G) (i : (Σ j, Y j) ⊕ B) :
    (R.algebra (R.perm g i)).range.map (LinearEquiv.conjAlgEquiv K (ρ.equiv g)).toAlgHom =
      (R.algebra i).range := by
  rcases i with (⟨j,y⟩|b)
  · let c := (LinearEquiv.conjAlgEquiv K (ρ.equiv g)).toAlgHom
    let d : End K (Fin (n (p j)) → K) →ₐ[K] End K (Fin (n (p j)) → K) :=
      (LinearEquiv.conjAlgEquiv K (S.lift g (p j))).toAlgHom
    have hd : (R.sub j (R.τ j g y)).range.map d = (R.sub j y).range := R.hn j g y
    have e : c.comp (S.f (p j)) = (S.f (p j)).comp d :=
      AlgHom.ext fun A => (S.realizes g (p j) A).symm
    change ((S.f (p j)).comp (R.sub j (R.τ j g y))).range.map c =
      ((S.f (p j)).comp (R.sub j y)).range
    rw [AlgHom.range_comp,AlgHom.range_comp,Subalgebra.map_map,e,← Subalgebra.map_map,hd]
  exact S.hn g (q b)

theorem generates : (⨆ i, (R.algebra i).range) = ⊤ := by
  let D := ⨆ i, (R.algebra i).range
  have hd (i) : (R.algebra i).range ≤ D := le_iSup (fun j => (R.algebra j).range) i
  apply top_unique
  rw [← S.full]
  apply iSup_le
  intro x
  rcases R.cover x with (⟨j,rfl⟩|⟨b,rfl⟩)
  · have h : (⨆ y, (R.sub j y).range) ≤ D.comap (S.f (p j)) := by
      apply iSup_le
      intro y
      rintro _ ⟨a,rfl⟩
      exact hd (.inl ⟨j,y⟩) ⟨a,rfl⟩
    rw [R.full] at h
    rintro _ ⟨a,rfl⟩
    exact h (Algebra.mem_top : a ∈ (⊤ : Subalgebra K (End K (Fin (n (p j)) → K))))
  exact hd (.inr b)

def system : System ρ R.perm (fun i => Fin (R.dim i) → K) where
  f := R.algebra
  hi := R.injective
  hc := R.commutes
  hn := R.normalizes
  full := R.generates

end Refinement
end GI.Vector.Coordinates.Decompose
