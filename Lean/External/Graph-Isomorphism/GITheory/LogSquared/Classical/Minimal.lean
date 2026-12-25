module

public import GITheory.LogSquared.Classical.Regular

@[expose] public section

/-!
# Extracting a matrix module from the multiplier alone

Minimize the dimension of a nonzero invariant subspace of the regular
action. The restrictions are invertible by finite dimensionality. No
assumption of semisimplicity is needed for this extraction.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module

variable {U Z K V : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : Data U Z K) (A : U → (V ≃ₗ[K] V))

def Stable (W : Submodule K V) : Prop := ∀ w, ∀ x ∈ W, A w x ∈ W

noncomputable def restrictTo (W : Submodule K V) (h : Stable A W) (w : U) :
    W ≃ₗ[K] W :=
  LinearEquiv.ofInjectiveEndo ((A w).toLinearMap.restrict (p := W) (q := W) (h w))
    fun _ _ e => Subtype.ext ((A w).injective (congrArg Subtype.val e))

theorem restrict_acts (ha : D.Acts A) (W : Submodule K V) (h : Stable A W) :
    D.Acts (restrictTo A W h) := by
  intro z w x
  exact Subtype.ext (ha z w x.val)

omit [AddCommGroup U] in
theorem minimal [Nontrivial V] :
    ∃ (W : Submodule K V) (h : Stable A W), W ≠ ⊥ ∧ Simple (restrictTo A W h) := by
  classical
  have ex : ∃ n : ℕ, ∃ W : Submodule K V, Stable A W ∧ W ≠ ⊥ ∧ finrank K W = n :=
    ⟨_,⊤,fun _ _ _ => Submodule.mem_top,top_ne_bot,rfl⟩
  obtain ⟨W,h,hW,hd⟩ := Nat.find_spec ex
  refine ⟨W,h,hW,?_⟩
  intro S hS hs
  have hm : Stable A (S.map W.subtype) := by
    rintro w _ ⟨x,hx,rfl⟩
    exact ⟨restrictTo A W h w x,hs w x hx,rfl⟩
  have hn : S.map W.subtype ≠ ⊥ := by
    have hpos : 0 < finrank K (S.map W.subtype) := by
      rw [Submodule.finrank_map_subtype_eq]
      exact finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hS)
    exact Submodule.nontrivial_iff_ne_bot.mp (finrank_pos_iff.mp hpos)
  apply Submodule.eq_top_of_finrank_eq
  refine le_antisymm S.finrank_le ?_
  rw [hd]
  exact Nat.find_min' ex ⟨_,hm,hn,Submodule.finrank_map_subtype_eq W S⟩

theorem implementing [IsAlgClosed K] [Fintype U] (hc : (Fintype.card U : K) ≠ 0) :
    ∃ (W : Submodule K (U → K)) (B : U → (W ≃ₗ[K] W)),
      W ≠ ⊥ ∧ D.Acts B ∧ Simple B ∧
      (∃ b : Basis U K (End K W), ∀ z, b z = (B z).toLinearMap) ∧
      Fintype.card U = (finrank K W)^2 := by
  obtain ⟨W,h,hn,hs⟩ := minimal D.regular
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hn
  have ha := D.restrict_acts D.regular D.regular_acts W h
  refine ⟨W,_,hn,ha,hs,⟨D.matrixBasis _ ha hs hc,?_⟩,D.dimension _ ha hs hc⟩
  intro z
  exact Basis.mk_apply _ _ _

end GI.LogSquared.Classical.Twist.Data
