module

public import GITheory.Abelian.Types.Operators

@[expose] public section

/-!
# Evaluation at a minimal set of vectors

Choose a minimal subset of a local spanning set whose annihilator also
annihilates a given nonzero simple vector. Removing one test vector leaves
a left ideal on which evaluation at that vector factors onto the target.
Minimality is used only in the proof and never in the support algorithm.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

variable {M : Type*} [AddCommGroup M] [Module F M] {σ : LinearRight F G M}
    {A S : Submodule F M} {f : M →ₗ[F] V}

def leftAction (σ : LinearRight F G M) (ρ : LinearRight F G V) : LinearRight F G (Pairs F M V) where
  act g := LinearMap.mulLeft F (pair σ ρ g)
  act_one T := by
    change pair σ ρ 1 * T = T
    rw [pair_one,one_mul]
  act_mul g h T := by
    change pair σ ρ (g*h) * T = pair σ ρ h * (pair σ ρ g * T)
    rw [pair_mul,mul_assoc]

def leftEval (F : Type*) [Field F] [Module F M] (V : Type*)
    [AddCommGroup V] [Module F V] (x : M) : Pairs F M V →ₗ[F] M where
  toFun T := T.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rightEval (F M : Type*) [Field F] [AddCommGroup M] [Module F M] [Module F V]
    (v : V) : Pairs F M V →ₗ[F] V where
  toFun T := T.2 v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def annihilator (σ : LinearRight F G M) (ρ : LinearRight F G V)
    (H : Subgroup G) (D : Set M) : Submodule F (Pairs F M V) where
  carrier := {T | T ∈ operators σ ρ H ∧ ∀ x ∈ D, T.1 x = 0}
  zero_mem' := ⟨Subalgebra.zero_mem _,fun _ _ => rfl⟩
  add_mem' h₁ h₂ := ⟨Subalgebra.add_mem _ h₁.1 h₂.1,fun x hx => by
    rw [Prod.fst_add,LinearMap.add_apply,h₁.2 x hx,h₂.2 x hx,zero_add]⟩
  smul_mem' c _ h := ⟨Subalgebra.smul_mem _ h.1 c,fun x hx => by
    rw [Prod.smul_fst,LinearMap.smul_apply,h.2 x hx,smul_zero]⟩

theorem annihilator_stable (σ : LinearRight F G M) (ρ : LinearRight F G V)
    (H : Subgroup G) (D : Set M) :
    StableOn (leftAction σ ρ) H (annihilator σ ρ H D) := by
  intro g hg T ht
  change pair σ ρ g * T ∈ _
  refine ⟨Subalgebra.mul_mem _ (pair_mem _ _ hg) ht.1,fun x hx => ?_⟩
  rw [Prod.fst_mul,mul_apply_eq_comp,ht.2 _ hx,map_zero]

theorem remove_test [Finite M] {v : V} (hv : v ≠ 0)
    (h : annihilator σ ρ H (S : Set M) ≤ (rightEval F M v).ker) :
    ∃ (x : M) (_ : x ∈ S) (D : Set M),
      annihilator σ ρ H D ⊓ (leftEval F V x).ker ≤ (rightEval F M v).ker ∧
      ¬ annihilator σ ρ H D ≤ (rightEval F M v).ker := by
  let P (D : Set M) := annihilator σ ρ H D ≤ (rightEval F M v).ker
  let W := {D : Set M | D ⊆ S ∧ P D}
  obtain ⟨D,⟨hD,hP⟩,hm⟩ := (Set.toFinite W).exists_minimal ⟨_,Set.Subset.rfl,h⟩
  have hd : D.Nonempty := by
    by_contra hn
    exact hv (hP (show (1 : Pairs F M V) ∈ annihilator σ ρ H D from
      ⟨Subalgebra.one_mem _,fun x hx => (hn ⟨x,hx⟩).elim⟩))
  obtain ⟨x,hx⟩ := hd
  refine ⟨x,hD hx,D \ {x},?_,?_⟩
  · intro T ht
    apply hP
    refine ⟨ht.1.1,fun y hy => ?_⟩
    by_cases he : y = x
    · subst y
      exact ht.2
    · exact ht.1.2 y ⟨hy,he⟩
  · intro he
    have hd' : D ⊆ D \ {x} := hm ⟨Set.sdiff_subset.trans hD,he⟩ Set.sdiff_subset
    exact (hd' hx).2 rfl

end GI.Abelian.Types
