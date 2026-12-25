module

public import Isomorphism.LogSquared.RelativeRAM.Series.Read

@[expose] public section

/-! # The abelian test does not enumerate a transversal -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.Service

namespace Section
variable {x : Fiber} (v : Section x)
theorem criterion :
    listGroup (NormalList.commutators v.K.upper v.K.upper) ≤ listGroup v.K.lower ↔
      v.abelian := by
  rw [abelian,← v.K.test_iff x.D,Tables.Fixed.Factor.test,List.all_eq_true]
  simp only [Fibers.member_spec x.D.base v.K.lower]
  rw [listGroup,Subgroup.closure_le]
  exact ⟨fun h a ha => h ha,fun h _ ha => h _ ha⟩

end Section

variable {x : α → Fiber} {v : ∀ i, Section (x i)}

namespace Read
variable (h : Read Γ v)
include h

theorem test : Num Γ (fun i => bit (v i).abelian) := by
  have hs := h.scope.degree
  apply ((h.high.commutators h.high hs).included h.low hs).congr
  intro i
  rw [← Atom.Grow.commutators_map,listGroup_map,listGroup_map,
    Subgroup.map_le_map_iff_of_injective (x i).D.base.injective]
  exact congrArg bit (propext (v i).criterion)

end Read

end GI.LogSquared.Wide.Wire.RelativeCascade
end
