module

public import GITheory.LogSquared.Classical.MatrixSpan
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-!
# Simple quotients without complete reducibility

Maximize the dimension of a proper invariant subspace. A submodule
of the quotient pulls back to an invariant subspace containing it.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module

variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V))

def Invariant (S : Submodule K V) : Prop := ∀ g, ∀ x ∈ S, ρ g x ∈ S

theorem maximal [FiniteDimensional K V] [Nontrivial V] :
    ∃ S : Submodule K V, Invariant ρ S ∧ S ≠ ⊤ ∧
      ∀ T : Submodule K V, S ≤ T → Invariant ρ T → T ≠ ⊤ → S = T := by
  classical
  have ex : ∃ n : ℕ, ∃ S : Submodule K V, Invariant ρ S ∧ S ≠ ⊤ ∧
      finrank K V - finrank K S = n := by
    refine ⟨_,⊥,?_,bot_ne_top,rfl⟩
    intro g x hx
    simp only [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]
  obtain ⟨S,hs,hn,hd⟩ := Nat.find_spec ex
  refine ⟨S,hs,hn,fun T hst ht hu => Submodule.eq_of_le_of_finrank_le hst ?_⟩
  have h := Nat.find_min' ex ⟨T,ht,hu,rfl⟩
  have := T.finrank_le
  omega

variable (S : Submodule K V) (hs : Invariant ρ S)

include hs

theorem invariant_image (g : G) : S.map (ρ g).toLinearMap = S := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hs g x hx
  intro x hx
  exact ⟨_,hs g⁻¹ x hx,by rw [map_inv]; exact (ρ g).apply_symm_apply _⟩

noncomputable def onQuotient : G →* ((V ⧸ S) ≃ₗ[K] (V ⧸ S)) where
  toFun g := Submodule.Quotient.equiv S S (ρ g) (invariant_image ρ S hs g)
  map_one' := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := S.mkQ_surjective y
    change S.mkQ (ρ 1 x) = S.mkQ x
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := S.mkQ_surjective y
    change S.mkQ (ρ (g*h) x) = S.mkQ (ρ g (ρ h x))
    rw [map_mul]
    rfl

omit hs in
theorem quotient_nontrivial (hn : S ≠ ⊤) : Nontrivial (V ⧸ S) := by
  by_contra! h
  apply hn
  rw [← S.ker_mkQ,LinearMap.ker_eq_top]
  exact LinearMap.ext fun _ => Subsingleton.elim _ _

theorem quotient_simple
    (hm : ∀ T : Submodule K V, S ≤ T → Invariant ρ T → T ≠ ⊤ → S = T) :
    Simple (fun g => onQuotient ρ S hs g) := by
  intro T hn ht
  have hle : S ≤ T.comap S.mkQ := by
    intro x hx
    change S.mkQ x ∈ T
    have e : S.mkQ x = 0 := LinearMap.mem_ker.mp (by rw [S.ker_mkQ]; exact hx)
    rw [e]
    exact T.zero_mem
  have hi : Invariant ρ (T.comap S.mkQ) := fun g x hx => ht g (S.mkQ x) hx
  by_contra h
  have hp : T.comap S.mkQ ≠ ⊤ := by
    intro e
    apply h
    rw [eq_top_iff]
    intro y _
    obtain ⟨x,rfl⟩ := S.mkQ_surjective y
    exact show x ∈ T.comap S.mkQ by rw [e]; exact Submodule.mem_top
  have eq := hm _ hle hi hp
  apply hn
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x,rfl⟩ := S.mkQ_surjective y
  rw [Submodule.mem_bot]
  apply LinearMap.mem_ker.mp
  rw [S.ker_mkQ,eq]
  exact hy

end GI.LogSquared.Classical.Twist.Data
