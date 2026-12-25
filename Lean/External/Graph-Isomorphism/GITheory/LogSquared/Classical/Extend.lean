module

public import GITheory.LogSquared.Classical.Implement

@[expose] public section

/-!
# Extending endomorphisms across copies of a simple module

All intertwiners together detect equality on the target. An operator
from the span of the source action extends along every intertwiner at
once. This provides the first factor action without a tensor basis.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module

variable {U Z K V W : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (D : Data U Z K) (A : U → (V ≃ₗ[K] V)) (B : U → (W ≃ₗ[K] W))

def Intertwines (T : V →ₗ[K] W) : Prop := ∀ z x, T (A z x) = B z (T x)

def Extends (R : End K V) (S : End K W) : Prop :=
  ∀ T : V →ₗ[K] W, Intertwines A B T → ∀ x, S (T x) = T (R x)

omit [AddCommGroup U] in
theorem extend_span (R : End K V)
    (hr : R ∈ Submodule.span K (Set.range fun z => (A z).toLinearMap)) :
    ∃ S, Extends A B R S := by
  induction hr using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z,rfl⟩ := hy
    exact ⟨(B z).toLinearMap,fun T ht x => (ht z x).symm⟩
  | zero => exact ⟨0,fun T _ x => (map_zero T).symm⟩
  | add X Y _ _ hx hy =>
    obtain ⟨S,hs⟩ := hx
    obtain ⟨R,hr⟩ := hy
    refine ⟨S+R,fun T ht x => ?_⟩
    rw [LinearMap.add_apply,LinearMap.add_apply,hs T ht,hr T ht,map_add]
  | smul a X _ hx =>
    obtain ⟨S,hs⟩ := hx
    refine ⟨a • S,fun T ht x => ?_⟩
    rw [LinearMap.smul_apply,LinearMap.smul_apply,hs T ht,map_smul]

variable [Fintype U] [Nontrivial V]

theorem detect_maps (ha : D.Acts A) (hb : D.Acts B) (hc : (Fintype.card U : K) ≠ 0)
    (R S : End K W) (he : ∀ T : V →ₗ[K] W, Intertwines A B T → ∀ x, R (T x) = S (T x)) :
    R = S := by
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one K hx
  apply LinearMap.ext
  intro y
  have h := D.recover A B ha hb (f.smulRight y) x
  rw [LinearMap.smulRight_apply,hf,one_smul] at h
  apply smul_right_injective W hc
  dsimp only
  rw [← map_smul,← map_smul,← h,map_sum,map_sum]
  exact Finset.sum_congr rfl fun z _ => he _ (D.intertwines A B ha hb _) _

variable [IsAlgClosed K] [FiniteDimensional K V]

theorem extension (ha : D.Acts A) (hs : Simple A) (hc : (Fintype.card U : K) ≠ 0)
    (R : End K V) : ∃ S, Extends A B R S := by
  apply extend_span
  rw [D.full_span A ha hs hc]
  exact Submodule.mem_top

end GI.LogSquared.Classical.Twist.Data
