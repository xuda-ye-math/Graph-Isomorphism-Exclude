module

public import GIReduce.LogSquared.Positions.BlockAnnihilate

@[expose] public section

/-! # Cut out exactly the values of the cyclic difference space -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Blocks.Sections

open GI.Position GI.Position.Batches GI.FiniteAlgebra Module

namespace CyclicValues
variable {A V W : Type} [Ring A] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] (P : W →ₗ[A] V) (v : V)
    (hv : ∀ y, ∃ a : A, a • v = y)

variable (k : Type) [Field k] [Algebra k A] [Module k W] [IsScalarTower k A W]

def value : (V →ₗ[A] P.ker) →ₗ[k] W :=
  (P.ker.subtype.restrictScalars k).comp (LinearMap.applyₗ' k v)

include hv in
theorem injective : Function.Injective (value P v k) :=
  Subtype.val_injective.comp (inject_eval v hv)

variable (b : Coordinates k W) (l : List A) (s : List W) [DecidableEq k]

abbrev rows := kernelRows s ((probes b l).map DFunLike.coe)

include hv in
theorem span (hl : ∀ a, a ∈ rowSpan k l ↔ a • v = 0)
    (hs : ∀ w, w ∈ rowSpan k s ↔ P w = 0) :
    rowSpan k (rows k b l s) = (value P v k).range := by
  have h (f : W → k) (hf : f ∈ (probes b l).map DFunLike.coe) :
      LinearOnSpace ⊤ f := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hf
    exact linearOnSpace_of_linearMap _ _
  ext w
  rw [rows,kernelRows_correct h le_top,hs,probe_iff]
  change _ ↔ ∃ f : V →ₗ[A] P.ker, (f v).val = w
  rw [possible P v hv]
  simp only [hl]

end CyclicValues

end GI.LogSquared.Positions.Mixed.Blocks.Sections
end
