module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Operator

@[expose] public section

/-!
# Uniqueness up to one scalar on the whole space

The relative operator of two solutions commutes with every indicated
input algebra. The permutation covers all the factors, so their join
makes the relative operator central in the full endomorphism algebra.
-/

noncomputable section

namespace GI.Vector.Coordinates.Independent

open GI.FiniteAlgebra Module Equiv PiTensorProduct
open scoped TensorProduct

variable {F G U I : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {ρ : LinearRight F G U} {π : G →* Perm I}
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]

namespace Route

variable (w : Route π) (S : Decompose.System ρ π V)

private theorem scalar (Z : End F U) [Nontrivial U]
    (h : ∀ i b, b ∈ (S.f (w.source i)).range → Z * b = b * Z) :
    ∃ c : F, ∀ x, Z x = c • x := by
  have he : (⊤ : Subalgebra F (End F U)) ≤
      Subalgebra.centralizer F ({Z} : Set (End F U)) := by
    rw [← S.full]
    apply iSup_le
    intro j
    obtain ⟨i,rfl⟩ := w.source.surjective j
    intro b hb
    apply (Subalgebra.mem_centralizer_iff F).mpr
    rintro _ (rfl : _ = Z)
    exact h i b hb
  have hc (b : End F U) : Z * b = b * Z :=
    (Subalgebra.mem_centralizer_iff F).mp (he (Algebra.mem_top : b ∈ _)) Z rfl
  obtain ⟨y,hy⟩ := exists_ne (0 : U)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one F hy
  refine ⟨f (Z y),fun x => ?_⟩
  have hx := LinearMap.congr_fun (hc (f.smulRight x)) y
  change Z (f y • x) = f (Z y) • x at hx
  rwa [hf,one_smul] at hx

variable [Fintype I] [DecidableEq I] [Module.Finite F U] [Nontrivial U]
    [∀ i, Module.Finite F (V i)]

theorem proportional (T : End F U) (hn : T ≠ 0) (ht : w.Solves S T) :
    ∃ c : Fˣ, ∀ x, T x = (c : F) • w.operator S x := by
  let A := w.operator S
  let Z := A.symm.toLinearMap * T
  have hz (i : I) (b : End F U) (hb : b ∈ (S.f (w.source i)).range) :
      Z * b = b * Z := by
    ext x
    apply A.injective
    change A (A.symm (T (b x))) = A (b (A.symm (T x)))
    rw [A.apply_symm_apply]
    have h := ht i b hb
    rw [← w.implements S i b hb] at h
    exact LinearMap.congr_fun h x
  obtain ⟨c,hc⟩ := w.scalar S Z hz
  have he (x : U) : T x = c • A x := by
    have h : A.symm (T x) = c • x := hc x
    rw [← map_smul,← h,A.apply_symm_apply]
  have ne : c ≠ 0 := by
    rintro rfl
    exact hn (LinearMap.ext fun x => (he x).trans (zero_smul F (A x)))
  exact ⟨Units.mk0 c ne,he⟩

theorem nonzero : (w.operator S).toLinearMap ≠ 0 := by
  intro h
  obtain ⟨x,hx⟩ := exists_ne (0 : U)
  exact hx ((w.operator S).injective ((LinearMap.congr_fun h x).trans (map_zero _).symm))

end Route

end GI.Vector.Coordinates.Independent

