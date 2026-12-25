module

public import GIReduce.LogSquared.Positions.TreeCenter

@[expose] public section

/-!
# All quotient centers and component idempotents are fixed by the residual kernel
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
    {C : Type} [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F] (x y : V)

variable [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)

open Batch
variable (t k : ℕ) (i : FrameIndex D B t k)

theorem residual_center (g : rowLabels D f hi B R x t k i)
    (hg : (rowProjection D f hi B R x t k i).rangeRestrict g ∈ rowKernel D f hi B R x t k i)
    {T : Type} [Ring T] (ψ : rowRing D f hi s hs B R b x field a t k i →+* T)
    (c d : rowRing D f hi s hs B R b x field a t k i)
    (hc : ∀ z : T, Commute (ψ c) z)
    (hd : let E := batchSection D f hi s hs B R b x field a
      (↑(E.lift g.val)⁻¹ : RowEnd F (initialSpace D f hi B R x)) *
        c.val * (E.lift g.val).val = d.val) : ψ d = ψ c := by
  obtain ⟨u,hu⟩ := residual_inner D f hi s hs B R b x field a t k i g hg
  have he : d = (↑u⁻¹ : rowRing D f hi s hs B R b x field a t k i) * c * u.val :=
    Subtype.ext (hd.symm.trans (hu c))
  rw [he,map_mul,map_mul,mul_assoc,(hc _).eq,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]

end Chart

end Mixed
end GI.LogSquared.Positions
end

