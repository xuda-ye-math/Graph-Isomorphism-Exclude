module

public import GIReduce.LogSquared.Positions.ChartMain

@[expose] public section

/-!
# Conjugating each locked row and pulling the intersection algebra back
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F D.lifted.ambient V C) {r : ℕ}

variable {B B' : Finset (Light A w u)} {z : D.lifted.ambient}
    (ht : z ∈ Main D) (hz : (subsets D.lifted.action).act (region B) z = region B')
include ht hz

theorem conjugate {U W : Submodule F V} (v : (globalHeavy D).Frame)
    (i : Option (Heavy A w u)) (g : R.batchGroup (batch D B') W)
    (hg : g ∈ localRow D R B' W (shifted (globalHeavy D) ⟨z,ht⟩ v) i) :
    z*g.val*z⁻¹ ∈ batch D B ∧
      ∀ h : z*g.val*z⁻¹ ∈ R.batchGroup (batch D B) U,
        ⟨z*g.val*z⁻¹,h⟩ ∈ localRow D R B U v i := by
  have hc := return_test (globalHeavy D) (globalLight D) ⟨z,ht⟩ _
    v i ((local_iff D R B' W g _ i).mp hg)
  exact ⟨⟨conjugate_within hz g.property.1.1,
    (Main D).mul_mem ((Main D).mul_mem ht g.property.1.2) ((Main D).inv_mem ht)⟩,
    fun h => (local_iff D R B U _ v i).mpr hc⟩

theorem pull_algebra (x : V) (E : Choices D R x) {c : Cˣ}
    (he : (span D R x (region B)).map (R.move z c).toLinearMap = span D R x (region B'))
    {a : RowEnd F (span D R x (region B'))} (ha : a ∈ algebra D R x E r B') :
    pull he a ∈ algebra D R x E r B := by
  have hb : Algebra.adjoin F ({pull he a} : Set (RowEnd F (span D R x (region B)))) ≤
      algebra D R x E r B := by
    refine le_iInf₂ fun L h => Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
    obtain ⟨v,hv,i,rfl⟩ := h
    let v' := shifted (globalHeavy D) ⟨z,ht⟩ v
    let L' := localRow D R B' (span D R x (region B')) v' i
    have hl : (globalHeavy D).length v' ≤ 4*r :=
      (shifted_length (globalHeavy D) ⟨z,ht⟩ v).le.trans hv
    exact (E B).pull_test (E B') _ L' he (conjugate D R ht hz v i)
      (Entry.test_le (E B') (heavy D (batch D B').subtype (names D B'))
        (light D (batch D B').subtype) r L' ⟨v',hl,i,rfl⟩ ha)
  exact hb (Algebra.subset_adjoin (Set.mem_singleton _))

end Chart

end Mixed
end GI.LogSquared.Positions
end

