module

public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Direct
public import GIMachine.Quartic.Affine.Height.Positions

@[expose] public section

/-!
# Reading the actual two layer slices

Each slot's filtration runs in the original kernel. Its witness or
part list is lifted back to this slot before all lists are combined.
The leftover subgroup uses the compressed union of the early and
central lists.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Visible

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful

variable {α : Type} {Γ : Formula.Context α} {x : α → Input} (hx : Given Γ x)
    (hm : ∀ i, 0 < (x i).F.m) (hp : ∀ i, FrameTable.Pointwise (x i).F)

include hx hm hp

theorem kernels :
    PermList (Γ.bindFin fun i => (x i).F.m)
      (fun z => ((x z.1).F.localKernel z.2).map fun g => g.val.val) := by
  let k := fun i => (x i).F.m
  exact localKernel (Γ := Γ.bindFin k) (d := fun z => (x z.1).d)
    (j := fun z => (x z.1).j) (F := fun z => (x z.1).F)
    (hx.size.liftFin k) (hx.parts.1.liftFin k) (fun z => hp z.1)
    ((hx.kernel hm).liftFin k) (hx.relations.liftFin k) Sigma.snd (Num.finIndex Γ k)

variable (o : First.Quartic.Inflation.Affine.Height.Operations)

include o

theorem partSlice (b : Option Bool) :
    Word Γ (fun i => ((x i).F.partSlice b).generatorBits) := by
  let k := fun i => (x i).F.m
  let F := fun i => (x i).F
  have h := First.Quartic.Inflation.Affine.Height.part (Γ := Γ.bindFin k) (d := fun z => (x z.1).d)
    (j := fun z => (x z.1).j) o (fun z => F z.1) Sigma.snd
    (hx.size.liftFin k) ((roots (F := F) (hx.kernel hm)).liftFin k) (kernels hx hm hp) b
  exact assemble (F := F) hx.size hx.parts.1 hp hx.relations (fun i a => (F i).localPart a b) h

theorem witnessSlice :
    Word Γ (fun i => (x i).F.witnessSlice.generatorBits) := by
  let k := fun i => (x i).F.m
  let F := fun i => (x i).F
  have h := First.Quartic.Inflation.Affine.Height.witness (Γ := Γ.bindFin k) (d := fun z => (x z.1).d)
    (j := fun z => (x z.1).j) o (fun z => F z.1) Sigma.snd
    (hx.size.liftFin k) ((roots (F := F) (hx.kernel hm)).liftFin k) (kernels hx hm hp)
  exact assemble (F := F) hx.size hx.parts.1 hp hx.relations
    (fun i a => ((F i).filtration a).witness.gens) h

theorem slice (b : Bool) : Word Γ (fun i => ((x i).stage b).slice.generatorBits) := by
  cases b with
  | false => exact partSlice hx hm hp o (some false)
  | true => exact witnessSlice hx hm hp o

theorem leftover : Word Γ (fun i => (x i).F.leftover.generatorBits) := by
  let F := fun i => (x i).F
  let l := fun i => ((F i).partSlice (some false)).gens
  let t := fun i => ((F i).partSlice none).gens
  have h : PermList Γ (fun i => (l i).map (x i).j.cover.group.subtype) :=
    partSlice hx hm hp o (some false)
  have h' : PermList Γ (fun i => (t i).map (x i).j.cover.group.subtype) :=
    partSlice hx hm hp o none
  exact reduce (j := fun i => (x i).j) hx.size (fun i => l i ++ t i) (by
    apply Word.congr (h.append h')
    intro i
    exact congrArg (Codec.permutation (x i).j.degree).list.put
      (List.map_append (f := (x i).j.cover.group.subtype) (l₁ := l i) (l₂ := t i)).symm)

theorem positions (b : Bool) : Num Γ (fun i => (x i).F.positionCount b) :=
  First.Quartic.Inflation.Affine.Height.positionCount (d := fun i => (x i).d) (j := fun i => (x i).j)
    o (fun i => (x i).F) hx.size (roots (F := fun i => (x i).F) (hx.kernel hm))
    (slots hx.parts.1) (kernels hx hm hp) b

end GI.Quartic.OrdinaryRAM.Regular.Layers.Visible
