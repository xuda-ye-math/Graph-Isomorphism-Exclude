module

public import Isomorphism.LogSquared.FrameRAM.GradeRadical
public import GIReduce.LogSquared.Positions.BlockRadical

@[expose] public section

/-! # Radical multiplication on a list of spanning rows -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Powers
variable {p m n : ℕ} [Fact p.Prime] {A V : Type} [Ring A] [AddCommGroup V]
    [Algebra (ZMod p) A] [Module (ZMod p) V] [Module A V] [IsScalarTower (ZMod p) A V]
    (r : List A) (vs : List V)

def images := (r ×ˢ vs).map fun z => z.1 • z.2

theorem span (W : Submodule A V)
    (hr : rowSpan (ZMod p) r = (Ring.jacobson A).restrictScalars (ZMod p))
    (hv : rowSpan (ZMod p) vs = W.restrictScalars (ZMod p)) :
    rowSpan (ZMod p) (images r vs) = (Ring.jacobson A • W).restrictScalars (ZMod p) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · intro x hx
    obtain ⟨⟨t,v⟩,ht,rfl⟩ := List.mem_map.mp hx
    obtain ⟨ha,hb⟩ := List.mem_product.mp ht
    have h₁ : t ∈ Ring.jacobson A := hr.le (row_mem ha)
    have h₂ : v ∈ W := hv.le (row_mem hb)
    change t • v ∈ Ring.jacobson A • W
    exact Submodule.smul_mem_smul h₁ h₂
  intro x hx
  let L := rowSpan (ZMod p) (images r vs)
  refine Submodule.smul_induction_on (p := fun y => y ∈ L)
    (show x ∈ Ring.jacobson A • W from hx) ?_ (fun _ _ => Submodule.add_mem _)
  intro t ht v hv'
  let act : A →ₐ[ZMod p] End (ZMod p) V := Algebra.lsmul (ZMod p) (ZMod p) V
  let ev := (LinearMap.applyₗ (R := ZMod p) (M₂ := V) v).comp act.toLinearMap
  have H : rowSpan (ZMod p) r ≤ L.comap ev := by
    apply Submodule.span_le.mpr
    intro a ha
    have K : rowSpan (ZMod p) vs ≤ L.comap (act a) := by
      apply Submodule.span_le.mpr
      intro w hw
      exact row_mem (List.mem_map.mpr ⟨(a,w),List.mem_product.mpr ⟨ha,hw⟩,rfl⟩)
    exact K (hv.ge hv')
  exact H (hr.ge ht)

end Powers

end GI.LogSquared.FrameRAM
end
