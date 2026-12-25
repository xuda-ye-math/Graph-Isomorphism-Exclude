module

public import GIReduce.LogSquared.Positions.TreeDualFlagAction

@[expose] public section

/-! # Finding a simple summand outside the processed subspace -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open Module Function
open scoped _root_.Classical
namespace Flag
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
open Submodule
variable {σ : G →* (V ≃ₗ[F] V)} {A Y U C : Submodule F V}

def Fresh (σ : G →* (V ≃ₗ[F] V)) (A Y : Submodule F V) :=
  StableSpace σ Y ∧ Y ≠ ⊥ ∧ Disjoint Y A

def Piece (σ : G →* (V ≃ₗ[F] V)) (A Y : Submodule F V) :=
  Fresh σ A Y ∧ ∀ U : Submodule F V, Fresh σ A U → U ≤ Y → Y ≤ U

theorem Piece.simple (h : Piece σ A Y) (k : StableSpace σ U) (e : ¬ Y ≤ U) :
    Disjoint Y U := by
  rw [disjoint_iff]
  by_contra hn
  have f : Fresh σ A (Y ⊓ U) :=
    ⟨fun g x hx => ⟨h.1.1 g x hx.1,k g x hx.2⟩,hn,h.1.2.2.mono_left inf_le_left⟩
  exact e ((h.2 _ f inf_le_left).trans inf_le_right)

theorem Piece.grows (h : Piece σ A Y) : A < A ⊔ Y := by
  refine lt_of_le_not_ge le_sup_left fun e => h.1.2.1 ?_
  have hy : Y ≤ A := le_sup_right.trans e
  exact (inf_eq_left.mpr hy).symm.trans h.1.2.2.eq_bot

theorem Piece.stable (h : Piece σ A Y) (a : StableSpace σ A) :
    StableSpace σ (A ⊔ Y) := by
  intro g x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (a g u hu) (h.1.1 g v hv)

theorem exists_piece [Finite V] (hc : IsCompl A C) (k : StableSpace σ C)
    (ha : A ≠ ⊤) : ∃ Y, Piece σ A Y := by
  let _ : Module.Finite F V := Module.Finite.of_finite
  have hn : C ≠ ⊥ := fun h => ha (by simpa [h] using hc.sup_eq_top)
  have ex : ∃ n, ∃ U : Submodule F V, Fresh σ A U ∧ finrank F U = n :=
    ⟨_,C,⟨k,hn,hc.disjoint.symm⟩,rfl⟩
  obtain ⟨Y,f,eq⟩ := Nat.find_spec ex
  refine ⟨Y,f,fun U hu le => ?_⟩
  by_contra ne
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le ne)
  exact (Nat.find_min ex (eq ▸ lt)) ⟨U,hu,rfl⟩

end Flag
end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
