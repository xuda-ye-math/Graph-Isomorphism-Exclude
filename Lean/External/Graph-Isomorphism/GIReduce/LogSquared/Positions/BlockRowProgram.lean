module

public import GIReduce.LogSquared.Positions.BlockRowLabels

@[expose] public section

/-!
# Installing the whole filtration on the label image of an ordered row comparison
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite
open Batch
namespace Operators
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    {R : Context F S V C} {U : Submodule F V}
    (E : R.Corrections ⊤ U) (Y : Subgroup S)
    {I : Type} (W : RightAction (R.batchGroup ⊤ U) I)
    (i : I)

variable [Y.Normal] {T : Type} [Group T] (π : S →* T) (hπ : π.ker = Y)
    (τ : (projection W i π).range → W.stabilizer i)
    (hτ : Function.RightInverse τ (projection W i π).rangeRestrict)

variable [Finite U] (k : Type) [Field k] [Algebra k F] [Module k U]
    [IsScalarTower k F U] (v w : U) (r : R.batchGroup ⊤ U)

variable {b : ℕ}
local instance tower {K L M : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup M] [Module K M] [Module L M] [IsScalarTower K L M]
    (B : Subalgebra L (RowEnd L M)) : IsScalarTower K Bᵐᵒᵖ M :=
  IsScalarTower.to₁₃₄ K L Bᵐᵒᵖ M

local instance finiteOp {K L M : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup M] [Module K M] [Module L M] [IsScalarTower K L M] [Finite M]
    (B : Subalgebra L (RowEnd L M)) : Module.Finite K Bᵐᵒᵖ := by
  have := finite B
  have : Finite Bᵐᵒᵖ := Finite.of_injective unop unop_injective
  exact Module.Finite.of_finite

local instance spaceFinite {K M : Type} [Field K] [AddCommGroup M] [Module K M] [Finite M] :
    FiniteDimensional K M := Module.Finite.of_finite

abbrev Input (b : ℕ) :=
  (rowCover E Y W i π hπ τ hτ k).Factory v ((E.lift r⁻¹).val.unop w) b

variable [Finite (projection W i π).range] (D : Input E Y W i π hπ τ hτ k v w r b)

def program : Query D.Answer (Stack.Reply (pairLabels E Y W i π hπ v w r)) :=
  D.solve.bind fun a =>
    .done ⟨a.answer,a.sound.trans (row_labels E Y W i π hπ τ hτ k v w r),a.short⟩

variable (f : ∀ q, D.Answer q)

theorem program_price {m d : ℕ} (hm : finrank k U ≤ m) (hb : b ≤ 2^d) :
    let ds := ((program E Y W i π hπ τ hτ k v w r D).requests f).map D.dim
    FrameTree.Levels.squares ds ≤ 5*m^2*2^d ∧ ∀ n ∈ ds, n ≤ m := by
  simp only [program,Query.requests_bind,Query.requests,List.append_nil]
  exact D.row_price f hm hb

end Operators

end Blocks

end Mixed
end GI.LogSquared.Positions
end

