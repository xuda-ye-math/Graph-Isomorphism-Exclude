module

public import GIReduce.LogSquared.Positions.TreeCheck

@[expose] public section

/-!
# Actual generators and a right transversal of the corrected kernel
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

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)

open Discrepancy
variable {S : Type} [Group S] (f : S →* HeavyProduct D) (hi : Function.Injective f)

attribute [local instance] productEq
variable [Fintype ι] [DecidableEq S] (s : List S) (hs : listGroup s = ⊤)
    (B : Finset (Heavy A w u))
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (ρ : ProjectiveRight F S V) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F]

def batchCap := 2^(2 * ∑ i ∈ B, activeBits D i)

def kernelTails :=
  tails (correctedKernel D f hi ρ B) _ (kernelCheck_iff D f hi s hs B ρ b) s (batchCap D B)

def kernelGenerators := (labelDomain D f hi).reduce
  (smallGenerators (correctedKernel D f hi ρ B) _ (kernelCheck_iff D f hi s hs B ρ b) s
    (batchCap D B))

theorem kernel_output :
    RightCosets.Output (correctedKernel D f hi ρ B) (kernelTails D f hi s hs B ρ b)
      (kernelGenerators D f hi s hs B ρ b) ∧
    (kernelTails D f hi s hs B ρ b).length ≤ batchCap D B ∧
    (kernelGenerators D f hi s hs B ρ b).length ≤ Fintype.card D.lifted.Point ^ 2 ∧
    Periods (S ⧸ correctedKernel D f hi ρ B) (2^(2 * ∑ i ∈ B, (productNamed D).width i)) := by
  let _ := product_finite D
  let _ := Finite.of_injective f hi
  have hx := label_bounds D f hi ρ B
  have hl : (correctedKernel D f hi ρ B).index ≤ batchCap D B := by
    rw [Subgroup.index_eq_card]
    exact hx.1
  have he := RightCosets.output _ _ (kernelCheck_iff D f hi s hs B ρ b) s _ hs hl
  exact ⟨⟨he.covers,he.distinct,by rw [kernelGenerators,Service.Domain.reduce_eq,he.generated]⟩,
    (RightCosets.count _ he.distinct he.covers).le.trans hl,
    (labelDomain D f hi).reduce_bound _,hx.2⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

