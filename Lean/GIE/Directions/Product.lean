module

public import GIE.Directions.Component

@[expose] public section

/-! # A polynomial loop over the ordered slots with one matrix of working storage -/

noncomputable section
namespace GIE.Directions

set_option maxHeartbeats 950000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Wide.Wire.LeafPlay GI.Vector.Affine GI.Vector.Affine.Frame.Chief
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped Classical

open scoped Root
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.Inflation.Affine GI.RAM.First.Labels
open GI.LogSquared GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.LogSquared.Coordinates.Native
open GIE.Positions
variable {α : Type} {Γ : Context α} {x : α → Root}

def partialMap (x : Root) (j : ℕ) : End (ZMod x.p) x.last.child.V :=
  (((x.chief.activeRows.take j).map (component x)).prod).restrictScalars (ZMod x.p)

theorem next (x : Root) (j : x.Index) :
    partialMap x (j.val+1) = partialMap x j.val *
      (component x (named x j)).restrictScalars (ZMod x.p) := by
  rw [partialMap,List.take_succ_eq_append_getElem j.isLt,List.map_append,
    List.prod_append,List.map_singleton,List.prod_singleton]
  rfl

def totalMap (x : Root) : End (ZMod x.p) x.last.child.V :=
  (operator x).restrictScalars (ZMod x.p)

theorem product (w : Word Γ (fun i => (x i).packet)) :
    Word Γ (fun i => (x i).endRow (totalMap (x i))) := by
  let t := Root.layers (z := x) w
  let n := fun i => (x i).chief.activeRows.length
  let v := fun i j => (x i).endRow (partialMap (x i) j)
  let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
  have zero : Word Γ (fun i => v i 0) := t.data.endOne
  have step : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    let h := (t.data.liftFin n).pull (Δ := Δ) id some (fun _ _ => rfl)
    have s := table (x := fun z : Σ i, Fin (n i) => x z.1) (w.liftFin n)
      Sigma.snd (Num.finIndex Γ n)
    have a := h.endMul (fun z => partialMap (x z.1) z.2.val)
      (fun z => (component (x z.1) (named (x z.1) z.2)).restrictScalars (ZMod (x z.1).p))
      (Word.input Δ none) (s.pull id some (fun _ _ => rfl))
    exact a.congr fun z => congrArg (x z.1).endRow (next _ z.2).symm
  have bound := (t.data.endWidth.add (Num.const _ 1)).add (t.data.endWidth.mul t.data.prime)
  have all := Word.iterateFin (v := v) zero t.activeLength step bound
    (fun i j _ => Coeff.vector_length (x i).last.child.coords.endomorphisms.tests
      (fun c => c (partialMap (x i) j)))
  exact all.congr fun i => by
    dsimp only [v,partialMap]
    rw [List.take_length]
    rfl

end GIE.Directions
