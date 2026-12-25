module

public import GITheory.Vector.Homogeneous.Split.Basic

@[expose] public section

/-!
# Blocks in a simple representation

Projecting the orbit of a nonzero vector onto a block proves both
transitivity and irreducibility on that block. The independent column
projections give the exact dimension formula.
-/

noncomputable section
namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Abelian Module

variable {F G V I : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K : Subgroup G}

namespace Partition

variable (S : Partition ρ I)

theorem transitive (hs : ρ.Simple) : S.τ.Transitive := by
  intro i j
  by_contra hn
  have : Nontrivial (S.W i) := S.nontrivial i
  obtain ⟨v,hv⟩ := exists_ne (0 : S.W i)
  have ht := ρ.orbit_forces hs (show v.val ≠ 0 from fun e => hv (Subtype.ext e))
    (S.cut j).ker (fun g => S.killed (fun h => hn ⟨g,h.symm⟩) (S.moved i g v.property))
  exact S.nonzero j (LinearMap.ker_eq_top.mp ht)

theorem block_simple (hs : ρ.Simple) (i : I) : (S.blockAction i).Simple := by
  intro U hu
  by_cases he : U = ⊥
  · exact Or.inl he
  right
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  have ht : U.comap (S.column i) = ⊤ := by
    apply ρ.orbit_forces hs (show v.val ≠ 0 from fun e => hn (Subtype.ext e))
    intro g
    change S.column i (ρ.act g v.val) ∈ U
    by_cases hg : S.τ.act i g = i
    · let a : S.τ.stabilizer i := ⟨g,hg⟩
      rw [← S.blockAction_val i a v,S.column_fixed]
      exact hu a ⟨_,hv,rfl⟩
    have hz : S.column i (ρ.act g v.val) = 0 :=
      Subtype.ext (S.killed (Ne.symm hg) (S.moved i g v.property))
    rw [hz]
    exact U.zero_mem
  apply top_unique
  intro x _
  have hx : S.column i x.val ∈ U := ht.ge Submodule.mem_top
  rwa [S.column_fixed] at hx

theorem block_irreducible (hs : ρ.Simple) (i : I) :
    GI.Linear.Irreducible (S.blockAction i).left := by
  refine ⟨S.nontrivial i,fun U h => S.block_simple hs i U ?_⟩
  intro g
  rintro _ ⟨v,hv,rfl⟩
  simpa only [LinearRight.left_apply,inv_inv] using h g⁻¹ v hv

variable [Fintype I]

def columns : V ≃ₗ[F] (∀ i, S.W i) :=
  LinearEquiv.ofBijective (LinearMap.pi S.column) (by
    constructor
    · intro x y he
      exact S.separate x y (fun i => congrArg Subtype.val (congrFun he i))
    intro x
    refine ⟨∑ i, (x i).val,?_⟩
    funext i
    apply Subtype.ext
    change S.cut i (∑ j, (x j).val) = (x i).val
    rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ h =>
      S.killed h.symm (x j).property)]
    exact S.fixed_of_mem (x i).property)

variable [Finite V]

theorem dimension : finrank F V = ∑ i, finrank F (S.W i) := by
  rw [S.columns.finrank_eq,finrank_pi_fintype]

omit [Fintype I] [Finite V] in
theorem equal_dimension (ht : S.τ.Transitive) (i j : I) :
    finrank F (S.W i) = finrank F (S.W j) := by
  obtain ⟨g,rfl⟩ := ht i j
  rw [← S.map_eq,ρ.map_dimension]

theorem dimension_eq (ht : S.τ.Transitive) (i : I) :
    finrank F V = Fintype.card I * finrank F (S.W i) := by
  rw [S.dimension]
  calc
    _ = ∑ _j : I, finrank F (S.W i) := Finset.sum_congr rfl (fun j _ => S.equal_dimension ht j i)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]

end Partition
end GI.Vector.Homogeneous.Split
