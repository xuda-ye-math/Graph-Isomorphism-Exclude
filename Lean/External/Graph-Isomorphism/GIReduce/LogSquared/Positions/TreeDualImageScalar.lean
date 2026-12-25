module

public import GIReduce.LogSquared.Positions.TreeDualImageEigen

@[expose] public section

/-!
# Exact commutation makes each split kernel lift scalar at a direct endpoint
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function GI.FiniteAlgebra GI.LogSquared.Classical.Natural Module Polynomial
variable {F V G H : Type} [Field F] [AddCommGroup V] [Module F V] [Group G] [Group H]
    (A : ProjectiveRight F G V) (f : G →* H) {n : ℕ}

theorem split_scalar [Module.Finite F V] (d : SplitAction A f n)
    (hi : InnerIrreducible A (MonoidHom.id G)) (k : G) (hk : k ∈ f.ker) :
    ∃ c : Fˣ, ∀ x, A.act k x = (c : F) • x := by
  rcases subsingleton_or_nontrivial V with hv|hv
  · exact ⟨1,fun x => Subsingleton.elim _ _⟩
  obtain ⟨z,c,hz,hs⟩ := d.splits k hk
  let u : End F V := (z : F) • (A.act k).toLinearMap
  obtain ⟨μ,hμ⟩ := eigen_of_power d.positive (u := u) hz hs
  have he : u.eigenspace μ = ⊤ := by
    refine (hi _ ?_).resolve_left hμ
    intro g x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    change (z : F) • A.act k (A.act g x) = μ • A.act g x
    rw [← d.exact_lifts g k hk x,← map_smul]
    change A.act g (u x) = _
    rw [hx,map_smul]
  have ha (x : V) : A.act k x = ((↑z⁻¹ : F) * μ) • x := by
    have hx := Module.End.mem_eigenspace_iff.mp
      (show x ∈ u.eigenspace μ from he.symm ▸ Submodule.mem_top)
    change (z : F) • A.act k x = μ • x at hx
    rw [mul_smul,← hx,← mul_smul,Units.inv_mul,one_smul]
  have hn : (↑z⁻¹ : F) * μ ≠ 0 := by
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    intro h
    have ht := ha x
    rw [h,zero_smul] at ht
    exact hx ((A.act k).injective (ht.trans (map_zero _).symm))
  exact ⟨Units.mk0 _ hn,ha⟩

open GI.FiniteAlgebra.Transport MulOpposite
variable {C : Type} [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]

theorem split_fibre [Module.Finite F V] (B : Context F G V C)
    (d : SplitAction B.action f n) (hi : InnerIrreducible B.action (MonoidHom.id G)) :
    scalarFibre B f :=
  split_scalar _ _ d hi

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

