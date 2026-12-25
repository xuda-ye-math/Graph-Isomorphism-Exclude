module

public import GITheory.LogSquared.Classical.Independent

@[expose] public section

/-!
# Transport of rational cells by the normalizer

The direction is changed by a linear equivalence on the elementary
subgroup, while the acting operator on the module is over the original
coefficient field. Its restriction gives the desired dimension inequality.
-/

namespace GI.LogSquared.Classical
open Multiplicative Module

variable {p : ℕ} [Fact p.Prime] {U V K I : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [Field K] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative U →* (V ≃ₗ[K] V))

structure Arrow (ρ : Multiplicative U →* (V ≃ₗ[K] V))
    (f g : U →ₗ[ZMod p] ZMod p) where
  move : U ≃ₗ[ZMod p] U
  transform : V ≃ₗ[K] V
  dual (v : U) : g (move v) = f v
  intertwine (v : U) (x : V) : act ρ (move v) (transform x) = transform (act ρ v x)

namespace Arrow
variable {ρ} {f g : U →ₗ[ZMod p] ZMod p} (A : Arrow ρ f g)

def reverse : Arrow ρ g f where
  move := A.move.symm
  transform := A.transform.symm
  dual v := by simpa using (A.dual (A.move.symm v)).symm
  intertwine v x := by
    apply A.transform.injective
    simp [← A.intertwine]

theorem carries {x : V} (hx : x ∈ cell ρ f) : A.transform x ∈ cell ρ g := by
  constructor
  · intro v hv
    obtain ⟨w,rfl⟩ := A.move.surjective v
    rw [A.dual] at hv
    rw [A.intertwine,hx.1 w hv]
  · intro v hv
    obtain ⟨w,rfl⟩ := A.move.surjective v
    rw [A.dual] at hv
    have h : avg ρ p w x = 0 := hx.2 w hv
    change avg ρ p (A.move w) (A.transform x) = 0
    unfold avg at h ⊢
    simpa only [map_sum,map_zero,← A.intertwine,map_smul] using congrArg A.transform h

def restrict : cell ρ f ≃ₗ[K] cell ρ g where
  toFun x := ⟨_,A.carries x.property⟩
  invFun x := ⟨_,A.reverse.carries x.property⟩
  left_inv x := Subtype.ext (A.transform.symm_apply_apply x.val)
  right_inv x := Subtype.ext (A.transform.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add A.transform x.val y.val)
  map_smul' a x := Subtype.ext (map_smul A.transform a x.val)

end Arrow

theorem orbit [Fintype I] [FiniteDimensional K V]
    (hp : (p : K) ≠ 0) (l : U →ₗ[ZMod p] ZMod p)
    (f : I → U →ₗ[ZMod p] ZMod p) (hf : Separate f)
    (ha : ∀ i, Nonempty (Arrow ρ l (f i))) :
    Fintype.card I * finrank K (cell ρ l) ≤ finrank K V := by
  have he (i : I) : finrank K (cell ρ (f i)) = finrank K (cell ρ l) := by
    obtain ⟨A⟩ := ha i
    exact A.restrict.finrank_eq.symm
  simpa only [he,Finset.sum_const,Finset.card_univ,smul_eq_mul] using dimensions ρ f hp hf

end GI.LogSquared.Classical
