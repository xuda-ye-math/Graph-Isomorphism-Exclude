module

public import Isomorphism.LogSquared.FrameRAM.BatchExact
public import GIReduce.LogSquared.Positions.TreePassiveProjection
public import GIReduce.LogSquared.Positions.TreeMembership

@[expose] public section

/-! # Use only the displayed labels and generators for corrected-kernel membership -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.LogSquared.Positions
variable (v : Node) (B : Finset v.v.P.I)
abbrev cutGroup := Passive.corrected v.axes v.passiveMap v.labels v.detects B v.v.q.task

theorem cut_iff (s : List v.H) (h : listGroup s = v.inside B) (g : v.H) :
    g ∈ v.cutGroup B ↔ (∀ i ∈ B, v.quiet g i) ∧
      ∀ j : Fin s.length, Discrepancy.Exact v.v.q.task.action g (s.get j) := by
  let X := Discrepancy.inside v.labels B
  let Y := Discrepancy.outside v.labels v.passiveMap B
  have e : listGroup s = Y.ker := h.trans (outside_eq _ _ _).symm
  let sep := Discrepancy.separate X Y
    (Discrepancy.joint B (Passive.joint _ _ _ v.detects))
  refine (Batch.on_generators v.v.q.task.action X.ker Y.ker sep (asMembers _ _ e)
    (asMembers_generated _ _ e) g).trans ?_
  apply and_congr
  · rw [MonoidHom.mem_ker]
    exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i.val i.property⟩
  constructor
  · intro t j
    let z := (⟨s.get j,List.get_mem s j⟩ : {x // x ∈ s})
    exact t _ (List.mem_map.mpr ⟨z,List.mem_attach _ _,rfl⟩)
  intro t x hx
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp z.property
  exact hj ▸ t j

end Node

end GI.LogSquared.FrameRAM
end
