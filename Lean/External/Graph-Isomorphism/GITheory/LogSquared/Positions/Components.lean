module

public import GITheory.LogSquared.Positions.AbelianCenter

@[expose] public section

/-!
# Commuting nonabelian components in an irreducible representation
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
open GI.Linear
variable {E V I : Type} [Field E] [AddCommGroup V] [Module E V]
    {J : Subgroup (V ≃ₗ[E] V)}

structure Pieces (J : Subgroup (V ≃ₗ[E] V)) (I : Type) where
  part : I → Subgroup J
  active : ∀ i, ¬ IsMulCommutative (part i)
  commute : ∀ i j, i ≠ j → part i ≤ Subgroup.centralizer (part j : Set J)
  simple : ∀ U : Submodule E V, (∀ i, StableFor (part i) U) → U = ⊥ ∨ U = ⊤
  perm : J →* Equiv.Perm I
  move : ∀ (g : J) i x, x ∈ part i → g*x*g⁻¹ ∈ part (perm g i)

namespace Pieces
variable (D : Pieces J I)

abbrev ringAt (i : I) := Scalar.algebra (D.part i)

theorem commute_op {i j : I} (hij : i ≠ j) (a : J) (ha : a ∈ D.part i)
    {u : Module.End E V} (hu : u ∈ D.ringAt j) : op J a * u = u * op J a := by
  have h : D.ringAt j ≤ Subalgebra.centralizer E {op J a} := by
    apply Algebra.adjoin_le
    rintro _ ⟨b,hb,rfl⟩
    apply (Subalgebra.mem_centralizer_iff E).mpr
    rintro _ rfl
    rw [← map_mul,← map_mul,Subgroup.mem_centralizer_iff.mp (D.commute i j hij ha) b hb]
  exact (Subalgebra.mem_centralizer_iff E).mp (h hu) _ (Set.mem_singleton _)

theorem commute_ring {i j : I} (hij : i ≠ j)
    {u v : Module.End E V} (hu : u ∈ D.ringAt i) (hv : v ∈ D.ringAt j) :
    u * v = v * u := by
  have h : D.ringAt i ≤ Subalgebra.centralizer E {v} := by
    apply Algebra.adjoin_le
    rintro _ ⟨a,ha,rfl⟩
    apply (Subalgebra.mem_centralizer_iff E).mpr
    rintro _ rfl
    exact (D.commute_op hij a ha hv).symm
  exact ((Subalgebra.mem_centralizer_iff E).mp (h hu) _ (Set.mem_singleton _)).symm

theorem zero_pair [Finite V] [Nontrivial V] (i : I) :
    ∃ u ∈ D.ringAt i, u ≠ 0 ∧ ∃ v ∈ D.ringAt i, v ≠ 0 ∧ u * v = 0 := by
  have : Finite (Module.End E V) := Finite.of_injective (fun u : Module.End E V => (u : V → V))
    (fun _ _ h => LinearMap.ext (congrFun h))
  by_contra! h
  have : NoZeroDivisors (D.ringAt i) := by
    constructor
    intro a b hab
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    by_contra hb
    exact h _ a.property (fun e => ha (Subtype.ext e)) _ b.property
      (fun e => hb (Subtype.ext e)) (congrArg Subtype.val hab)
  have := NoZeroDivisors.to_isDomain (D.ringAt i)
  have he := Finite.isDomain_to_isField (D.ringAt i)
  apply D.active i
  apply isMulCommutative_iff.mpr
  intro a b
  apply Subtype.ext
  apply Linear.op_injective
  exact congrArg (fun z : D.ringAt i => z.val)
    (he.mul_comm ⟨_,Scalar.mem _ a.property⟩ ⟨_,Scalar.mem _ b.property⟩)

end Pieces
end Test

end GI.LogSquared.Positions
end

