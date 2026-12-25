module

public import GIReduce.LogSquared.Positions.TreeImage
public import GIReduce.LogSquared.Positions.TreeInner

@[expose] public section

/-!
# Inner action of the residual kernel on the entire row algebra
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

abbrev rowRing := localAlgebra (batchSection D f hi s hs B R b x field a)
  (complementMap D f B).ker (rowPermutation D f hi B R x t k) i

theorem residual_inner (g : rowLabels D f hi B R x t k i)
    (hg : (rowProjection D f hi B R x t k i).rangeRestrict g ∈ rowKernel D f hi B R x t k i) :
    let E := batchSection D f hi s hs B R b x field a
    let A' := rowRing D f hi s hs B R b x field a t k i
    ∃ u : A'ˣ, ∀ c : A', (↑(E.lift g.val)⁻¹ : RowEnd F (initialSpace D f hi B R x)) *
        c.val * (E.lift g.val).val = ((↑u⁻¹ : A')*c*u.val).val := by
  intro E A'
  obtain ⟨h,hh,he⟩ := hg
  have hc := batchSection_kernel D f hi s hs B R b x field a h.val hh
  obtain ⟨v,hv⟩ := same_image E (complementMap D f B).ker (rowPermutation D f hi B R x t k)
    i (complementMap D f B) rfl g h (congrArg Subtype.val he.symm)
  refine ⟨v,conjugation_inner A' (E.lift h.val) (E.lift g.val) v hv ?_⟩
  exact fun _ ha => kernel_commutes E _ (rowPermutation D f hi B R x t k) i
    (actual_commutation D f hi B R) h.val hh hc ha

end Chart

end Mixed
end GI.LogSquared.Positions
end

