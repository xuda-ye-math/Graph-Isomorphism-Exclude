module

public import GIReduce.LogSquared.Positions.TreeDualFlagPiece

@[expose] public section

/-! # The growing semisimple part survives passage to a new quotient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open Module Function
open scoped _root_.Classical
namespace Flag
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
open Submodule
variable {σ : G →* (V ≃ₗ[F] V)} {A Y U C : Submodule F V}

def Clear (σ : G →* (V ≃ₗ[F] V)) (A : Submodule F V) :=
  ∀ U, StableSpace σ U → ¬ A ≤ U →
    ∃ X : Submodule F V, X ≤ A ∧ StableSpace σ X ∧ X ≠ ⊥ ∧ Disjoint X U

theorem keeps (hc : IsCompl U C) (h : StableSpace σ U)
    (k : StableSpace σ A) (e : A ≤ U) : StableSpace (split σ hc h) A := by
  intro g x hx
  rw [left σ hc h g (e hx)]
  exact k g _ hx

theorem before (hc : IsCompl U C) (h : StableSpace σ U)
    (k : StableSpace σ A) (e : A ≤ U) {D : Submodule F V}
    (l : StableSpace (split σ hc h) D) : StableSpace σ (A ⊓ D) := by
  intro g x hx
  refine ⟨k g _ hx.1,?_⟩
  rw [← left σ hc h g (e hx.1)]
  exact l g x hx.2

theorem enlarge (a : StableSpace σ A) (s : Clear σ A) (y : Piece σ A Y)
    (hc : IsCompl (A ⊔ Y) C) : Clear (split σ hc (y.stable a)) (A ⊔ Y) := by
  intro D hd missing
  by_cases e : A ≤ D
  · have ne : ¬ Y ≤ D := fun t => missing (sup_le e t)
    refine ⟨Y,le_sup_right,keeps hc _ y.1.1 le_sup_right,y.1.2.1,?_⟩
    have w := y.simple (before hc _ y.1.1 le_sup_right hd) (fun t => ne (t.trans inf_le_right))
    exact disjoint_iff.mpr (by simpa only [← inf_assoc,inf_idem] using w.eq_bot)
  obtain ⟨X,hx,k,ne,b⟩ := s _ (before hc _ a le_sup_left hd) (fun t => e (t.trans inf_le_right))
  have le : X ≤ A ⊔ Y := hx.trans le_sup_left
  refine ⟨X,le,keeps hc _ k le,ne,?_⟩
  apply Submodule.disjoint_def.mpr
  exact fun x ht hu => Submodule.disjoint_def.mp b x ht ⟨hx ht,hu⟩

theorem finish (s : Clear σ A) (e : A = ⊤) : Escapes σ := by
  intro D k ne
  obtain ⟨X,_,h⟩ := s D k (fun h => ne (top_unique (e ▸ h)))
  exact ⟨X,h⟩

end Flag
end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
