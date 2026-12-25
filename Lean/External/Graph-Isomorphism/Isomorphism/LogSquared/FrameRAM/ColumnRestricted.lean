module

public import Isomorphism.LogSquared.FrameRAM.Column
public import GIReduce.LogSquared.Positions.TreeCutSpaces

@[expose] public section

/-! # The action restricted to one column and its exact ambient cost -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
namespace Column
variable (v : Node) (i : Fin v.B.m)

abbrev project := operator v.B.coeff v.V i
abbrev ambient := LinearMap.range (project v i)
abbrev cut (x : v.V) := slice v.B.coeff i x
abbrev space (x : v.V) := (cut v i x).submoduleOf (ambient v i)
abbrev family := Cut.coverOf v.v.q.task.action

theorem contained (x : v.V) : cut v i x ≤ ambient v i := by
  rintro _ ⟨x,_,rfl⟩
  exact ⟨x,rfl⟩

theorem commutes (g : v.H) (x : v.V) :
    v.operator g (project v i x) = project v i (v.operator g x) :=
  v.v.q.task.commutes g x (v.B.coeff i)

theorem stable : (family v).Stable (ambient v i) := by
  intro g
  change (ambient v i).map (v.operator g).toLinearMap = ambient v i
  apply le_antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨v.operator g x,(commutes v i g x).symm⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := (v.operator g).surjective x
  exact ⟨_,⟨y,rfl⟩,commutes v i g y⟩

abbrev action := Cut.projective ((family v).inside (stable v i))

theorem cost (h : v.Thin) (x : v.V) :
    finrank v.F (space v i x) * finrank v.F (ambient v i) ≤ finrank v.F v.V := by
  rw [space,(Submodule.submoduleOfEquivOfLe (contained v i x)).finrank_eq]
  exact h.size i x
end Column

end Node

end GI.LogSquared.FrameRAM
end
