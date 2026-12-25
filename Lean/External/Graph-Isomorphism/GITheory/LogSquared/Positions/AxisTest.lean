module

public import GITheory.LogSquared.Positions.AxisLift
public import GITheory.LogSquared.Positions.PatternTest

@[expose] public section

/-!
# A simple power in the central quotient supplies the three-vector test
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open Subgroup
open scoped GI.Linear
variable [Finite V] [IsSimpleGroup T] [Group.IsPerfect T] {p : J →* T}
variable {I S : Type} [Group S] [IsSimpleGroup S] [Group.IsPerfect S]
    [Nonempty I] {M : Subgroup (J ⧸ center J)} [M.Normal] (e : M ≃* (I → S))
    (c : Critical p)
include c

theorem Critical.pieces_with_reps :
    ∃ D : Pieces J I, D.perm = (Simple.indexPerm e).comp (QuotientGroup.mk' (center J)) ∧
    ∀ i, ∃ f : S → J, ∀ a ∈ D.part i, ∃ s, a * (f s)⁻¹ ∈ center J := by
  classical
  let π := QuotientGroup.mk' (center J)
  have hz : π.ker ≤ center J := (QuotientGroup.ker_mk' _).le
  let D := fun i => Classical.choice (RadicalFree.exists_lift π (QuotientGroup.mk'_surjective _)
    (Axis.axis e i) (Axis.injective e i))
  let N := ⨆ i, (D i).L
  have hn : N.Normal := Axis.normal_join e hz D
  have hle (i : I) : (D i).L ≤ N := le_iSup (fun j => (D j).L) i
  have hnc : ¬ N ≤ center J := by
    intro he
    let i := Classical.arbitrary I
    exact Axis.active e D i (le_centralizer_iff_isMulCommutative.mp
      (((hle i).trans he).trans (center_le_centralizer _)))
  refine ⟨⟨fun i => (D i).L,Axis.active e D,?_,?_,(Simple.indexPerm e).comp π,
    Axis.moving e hz D⟩,rfl,?_⟩
  · intro i j hij
    exact (D i).commute (D j) hz (Axis.commute e hij)
  · intro U hu
    have hu' : N ≤ preserver U := iSup_le fun i => stable_le _ U (hu i)
    exact (c.irreducible N hnc).invariant U fun a x hx => (hu' a.property x).mpr hx
  · intro i
    choose f hf using (D i).onto
    refine ⟨fun s => (f s).val,?_⟩
    intro a ha
    let x : (D i).L := ⟨a,ha⟩
    refine ⟨(D i).proj x,hz ?_⟩
    rw [MonoidHom.mem_ker,map_mul,map_inv,(D i).agrees,hf]
    exact mul_inv_eq_one.mpr ((D i).agrees x)

theorem Critical.pieces :
    ∃ D : Pieces J I, D.perm = (Simple.indexPerm e).comp (QuotientGroup.mk' (center J)) := by
  obtain ⟨D,hd,_⟩ := c.pieces_with_reps e
  exact ⟨D,hd⟩

theorem Critical.axis_test [Finite I]
    (hk : ((Simple.indexPerm e).comp (QuotientGroup.mk' (center J))).ker ≤ p.ker) :
    Sees p 14 := by
  have := c.primitive.1.nontrivial
  obtain ⟨D,hd⟩ := c.pieces e
  exact D.three p c.onto (by rwa [hd]) (by decide)

end Test

end GI.LogSquared.Positions
end

