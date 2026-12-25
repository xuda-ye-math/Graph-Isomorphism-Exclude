module

public import Isomorphism.LogSquared.TerminalRAM.Index
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Operator.Solve
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Restrict

@[expose] public section

/-! # Recovering the invisible subgroup from the selected cyclic lifts -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 920000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideEnd

open GI.RAM.First.Quartic.Inflation
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Vector.Homogeneous.Relative GI.Position.Batches GI.FiniteAlgebra
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {e : ℕ} {α : Type} {Γ : Context α} {x : α → Scene e}

namespace Scene

variable (x : Scene e)

abbrev preimage := x.y.problem.preimage x.leaf.core.1

def probe (ho : x.N.points.Nodup) : RegularKernel.Scene where
  q := x.parent
  ordered := ho
  G := x.preimage
  into := x.preimage.subtype
  faithful := x.preimage.subtype_injective
  s := x.S.subgroupList
  full := x.S.subgroup_generated
  soluble := LiftList.solvable _ _

theorem projected_lifts (ho : x.N.points.Nodup) :
    (x.probe ho).s.map (x.probe ho).act = x.S.gens.map (cover x.N) :=
  show x.S.subgroupList.map (fun g => cover x.N g.val) = _ from
  List.map_map.symm.trans (congrArg (List.map (cover x.N))
    (Solvable.Additive.member_projection _ x.S.gens x.S.generated))

abbrev raw := x.S.output.map x.preimage.subtype

theorem projected_kernel (ho : x.N.points.Nodup) :
    (x.probe ho).kernel.map (x.probe ho).act = x.raw.map (cover x.N) := by
  erw [raw,List.map_map]
  rfl

end Scene

theorem Input.relations (h : Input Γ x) (ordered : ∀ i, (x i).N.points.Nodup) :
    PermList Γ (fun i => (x i).S.relations.map (cover (x i).N)) := by
  have inp : RegularKernel.Input Γ (fun i => (x i).probe (ordered i)) :=
    ⟨h.core.data,Word.congr h.lifts fun i =>
      congrArg (Codec.permutation _).list.put ((x i).projected_lifts (ordered i)).symm⟩
  have sol : PermList Γ (fun i => (x i).raw.map (cover (x i).N)) :=
    Word.congr inp.solve fun i =>
      congrArg (Codec.permutation _).list.put ((x i).projected_kernel (ordered i))
  exact Atom.Probe.short (fun i => (x i).view) (fun i => (x i).raw) h.core.data.degree sol


end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideEnd
end
