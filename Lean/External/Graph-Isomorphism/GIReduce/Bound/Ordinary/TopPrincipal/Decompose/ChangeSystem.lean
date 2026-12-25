module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.System
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.ChangeMap

@[expose] public section

/-!
# Extension of a full system to a working field

The conjugation formula holds on the extended native generators.
These generate the extended slot algebras, which still commute and
together generate the whole endomorphism algebra.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module GI.Vector.Affine.Frame GI.FiniteAlgebra
open scoped TensorProduct

namespace System

variable {X G K U : Type} [Field K] [AddCommGroup U] [Module K U] [Group G]
    {ρ : LinearRight K G U} {π : G →* Equiv.Perm X} {n : X → ℕ}
    (S : System ρ π (fun i => Fin (n i) → K))
    (E : Type) [Field E] [Algebra K E]

theorem change_onEnd (ρ : LinearRight K G U) (g : G) (A : End K U) :
    (FourthPower.change E ρ).onEnd.act g (A.baseChange E) =
      (ρ.onEnd.act g A).baseChange E := by
  change (ρ.act g).baseChange E * A.baseChange E * (ρ.act g⁻¹).baseChange E =
    (ρ.act g * A * ρ.act g⁻¹).baseChange E
  rw [LinearMap.baseChange_mul,LinearMap.baseChange_mul]

variable [Module.Finite K U] [Nontrivial U]

theorem change_full :
    (⨆ i, (changeMap E (S.f i)).range) = ⊤ := by
  let D := ⨆ i, (changeMap E (S.f i)).range
  let b := End.baseChangeHom K E U
  have h : (⨆ i, (S.f i).range) ≤ (D.restrictScalars K).comap b := by
    apply iSup_le
    intro i
    rintro _ ⟨a,rfl⟩
    have hle : (changeMap E (S.f i)).range ≤ D :=
      le_iSup (fun j => (changeMap E (S.f j)).range) i
    exact hle ⟨_,changeMap_apply E (S.f i) a⟩
  rw [S.full] at h
  apply top_unique
  rw [← extended_end (U := U) (K := K) E]
  apply Algebra.adjoin_le
  rintro _ ⟨a,rfl⟩
  exact h (Algebra.mem_top : a ∈ (⊤ : Subalgebra K (End K U)))

theorem change_normal (g : G) (i : X) :
    (changeMap E (S.f (π g i))).range.map
      (LinearEquiv.conjAlgEquiv E ((FourthPower.change E ρ).equiv g)).toAlgHom =
      (changeMap E (S.f i)).range := by
  rw [changeMap_range,changeMap_range,AlgHom.map_adjoin]
  congr 1
  apply Set.ext
  intro x
  constructor
  · rintro ⟨_,⟨A,rfl⟩,rfl⟩
    refine ⟨LinearEquiv.conjAlgEquiv K (S.lift g i) A,?_⟩
    dsimp only
    rw [S.realizes]
    exact (change_onEnd E ρ g _).symm
  · rintro ⟨B,rfl⟩
    obtain ⟨A,rfl⟩ := (LinearEquiv.conjAlgEquiv K (S.lift g i)).surjective B
    refine ⟨_,⟨A,rfl⟩,?_⟩
    dsimp only
    rw [S.realizes]
    exact change_onEnd E ρ g _

theorem change_commute (i j : X) (h : i ≠ j)
    (a : End E (Fin (n i) → E)) (b : End E (Fin (n j) → E)) :
    Commute (changeMap E (S.f i) a) (changeMap E (S.f j) b) := by
  have ha := (changeMap_range E (S.f i)).le (show changeMap E (S.f i) a ∈
    (changeMap E (S.f i)).range from ⟨a,rfl⟩)
  have hb := (changeMap_range E (S.f j)).le (show changeMap E (S.f j) b ∈
    (changeMap E (S.f j)).range from ⟨b,rfl⟩)
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb
  rintro _ ⟨y,rfl⟩
  apply Commute.symm
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha
  rintro _ ⟨x,rfl⟩
  exact (S.hc i j h x y).symm.map (End.baseChangeHom K E U)

def change : System (FourthPower.change E ρ) π (fun i => Fin (n i) → E) where
  f i := changeMap E (S.f i)
  hi i := changeMap_injective E (S.f i)
  hc := S.change_commute E
  hn := S.change_normal E
  full := S.change_full E

theorem change_apply (i : X) (A : End K (Fin (n i) → K)) :
    (S.change E).f i ((Isotropic.e K E (n i)).conj (A.baseChange E)) =
      (S.f i A).baseChange E := changeMap_apply E (S.f i) A

end System
end GI.Vector.Coordinates.Decompose
