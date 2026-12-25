module

public import Isomorphism.LogSquared.FrameRAM.ReadingSelect

@[expose] public section

/-! # Recognize a center arrow by its computed destination -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.SingleExponential.Operators.LabelOrder
open GI.Auxiliary.Residue
open Blocks.Motion
namespace Splitting

namespace Reduction
variable {p n : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    [Finite A] (b : Basis (Fin n) (ZMod p) A)

attribute [local instance] finiteResidue
variable {G : Type} [Group G] {N : Subgroup G} [N.Normal] {σ : G → A ≃+* A}
    (H : Law σ N) {j k : Index (reducedBasis b)} {g : G}

abbrev reading (j k : Index (reducedBasis b)) (g : G) :=
  Blocks.readArrow (center b H) j k (QuotientGroup.mk' N g)

theorem reading_iff :
    (reading b H j k g).isSome ↔
      (motion b H).action.act j (QuotientGroup.mk' N g) = k := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨y,hy⟩
    exact ((Blocks.read_eq _ _ _ _ _).mp hy).choose
  · intro e
    exact ⟨_,center_arrow b H (FieldAction.hit_iff.mp e)⟩

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end
