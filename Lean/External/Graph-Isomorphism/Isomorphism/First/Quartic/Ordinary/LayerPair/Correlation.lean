module

public import Isomorphism.First.Quartic.Ordinary.LayerPair.Fiber
public import Isomorphism.First.Quartic.Projection.Wide.Lifting
public import GIMachine.First.Quartic.Projection.Inflation.Plan.Slice

@[expose] public section

/-!
# Recover the first correlation on the two input cosets

Shorten the upper generators using the degree of the original cover.
Lift in the two cosets simultaneously and return their actions in
adjacent order, with no assumption on the semantic reply.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Pair

noncomputable section

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {α : Type} {Γ : Formula.Context α} {x : α → Input}

open GI.RAM.ShortRead GI.Faithful.Layer

theorem reduced (hx : Given Γ x)
    (y : ∀ i, GeneratorCoset (x i).j.cover.group)
    (hy : Word Γ (fun i => (x i).j.encodeReply (some (y i)))) :
    Word Γ (fun i => Pullback.coset (x i).j.cover.group.subtype
      (Slice.upperShort (j := (x i).j) (y i))) := by
  let u := fun i => (x i).j.cover.group.subtype
  have raw := Pullback.content u (fun i => some (y i)) hx.size hy
  obtain ⟨hg,hr⟩ := Pullback.parts u y hx.size raw
  have gs : PermList Γ (fun i =>
      ((x i).j.base.domain.reduce (y i).generators).map (u i)) := by
    apply Word.congr (hg.compressed hx.size)
    intro i
    exact congrArg (Codec.permutation _).list.put
      (First.Quartic.Inflation.Plan.reduce_map (x i).j.base _).symm
  exact Word.append gs hr

theorem correlation (hx : Given Γ x) (b : Bool)
    (hs : Word Γ (fun i => ((x i).stage b).slice.generatorBits))
    (y : ∀ i, GeneratorCoset (x i).j.cover.group)
    (hy : Word Γ (fun i => (x i).j.encodeReply (some (y i)))) :
    Word Γ (fun i => (x i).pair (((x i).stage b).slice.correlation (y i))) := by
  apply scatter hx
  exact QuarticProjection.Wide.Joint.liftPair
    (fun i => (x i).j.cover.group.subtype) (fun i => (x i).j.cover.group.subtype_injective)
    (fun i => ((x i).stage b).slice.gens) hx.size hs
    (fun i => (x i).j.left) (fun i => (x i).j.right)
    (fun i => Slice.upperShort (j := (x i).j) (y i)) hx.left hx.right (reduced hx y hy)

end

end GI.Quartic.OrdinaryRAM.Regular.Layers.Pair
