module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Images
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Pair

@[expose] public section

/-!
# Computing the stabilizer lists on the two supplied generating sets
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Split

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.FiniteAlgebra.Transport

private theorem project_members {G Y : Type} [Group G] (S : Subgroup G)
    (l : List G) (hl : listGroup l = S) (f : G → Y) :
    (asMembers S l hl).map (f ∘ S.subtype) = l.map f := by
  rw [asMembers,List.map_map]
  exact List.attach_map_val (l := l) (f := f)

namespace Scene

variable (x : Scene)

variable (i : x.I)

abbrev gens := x.A.blockRows x.S i x.N.gens
abbrev roots := x.A.blockRows x.S i x.A.roots

theorem gen_projection : (x.F i).gens.map (cover (x.F i)) = (x.gens i).map x.carrier :=
  project_members (x.A.fix x.S i) _ (x.A.blockRows_generates x.S i) x.carrier

theorem root_projection : (x.relative i).roots.map (cover (x.F i)) = (x.roots i).map x.carrier := by
  change (x.A.blockRoots x.S i).map (cover (x.F i)) = _
  erw [GI.Vector.Homogeneous.Relative.blockRoots,List.map_map]
  exact project_members _ _ (x.A.blockRows_roots x.S i) x.carrier

theorem base_projection : x.probeFrame.gens.map (cover x.probeFrame) =
    x.baseChild.roots.map (cover (x.F x.base)) :=
  project_members _ _ x.baseChild.kernel (cover (x.F x.base))

end Scene

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Input Γ x)

include h

variable (i : ∀ a, (x a).I) (hi : Num Γ (fun a => (i a).val))

include hi

theorem blockGenerators :
    PermList Γ (fun a => ((x a).F (i a)).gens.map (cover ((x a).F (i a)))) := by
  have hl := h.stabilized i hi (fun a => (x a).N.gens) h.data.columns.gens
  exact Word.congr hl (fun a => congrArg (Codec.permutation _).list.put
    ((x a).gen_projection (i a)).symm)

theorem blockRoots :
    PermList Γ (fun a => ((x a).relative (i a)).roots.map (cover ((x a).F (i a)))) := by
  have hl := h.stabilized i hi (fun a => (x a).A.roots) h.data.roots
  exact Word.congr hl (fun a => congrArg (Codec.permutation _).list.put
    ((x a).root_projection (i a)).symm)

theorem genCount : Num Γ (fun a => ((x a).F (i a)).gens.length) :=
  Atom.Probe.count (l := fun a => ((x a).F (i a)).gens)
    (f := fun a => cover ((x a).F (i a))) (h.blockGenerators i hi)

omit hi in
theorem probeGenerators :
    PermList Γ (fun a => (x a).probeFrame.gens.map (cover (x a).probeFrame)) :=
  Word.congr (h.blockRoots (fun a => (x a).base) (Num.const _ 0))
    (fun a => congrArg (Codec.permutation _).list.put (x a).base_projection.symm)

end Input

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
