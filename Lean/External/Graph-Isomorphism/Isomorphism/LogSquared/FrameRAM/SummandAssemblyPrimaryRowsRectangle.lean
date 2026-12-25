module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryRowsStored
public import Isomorphism.LogSquared.FrameRAM.MarkComparison

@[expose] public section

/-! # Pad and transpose charged row lists in the rectangular basis -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.RAM.Auxiliary.SingleExponential GI.Service
namespace Primary
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections GI.RAM.Auxiliary.SingleExponential.BasisRAM
open scoped GI.LogSquared.Positions.Mixed.Stack
open Double.Base
namespace Rows
variable {w : α → Route} {s : ∀ i, Source (w i)} {d : ∀ i, Equation (s i)}
  {r : ∀ i, Rows (d i)}
attribute [local instance] Equation.finite Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower
namespace Read
variable (h : Read Γ r)
include h

theorem count : Num Γ (fun i => (r i).count) :=
  (Elimination.count h.xs).add (Elimination.count h.ys)

theorem domain : BasisRAM.Shown Γ (fun i => (r i).dom) :=
  ⟨h.data.base.prime,h.count⟩

theorem expand (x : ∀ i, List (d i).V) (hx : Word Γ (fun i => matrix (d i).b (x i))) :
    Word Γ (fun i => vector (r i).frame (rect (x i) (w i).p (r i).count)) := by
  apply BasisRAM.Map.packed (a := fun i => (r i).dom) (b := fun i => (d i).b)
  refine ⟨h.domain,h.data.base,h.domain.collect _ _ ?_⟩
  let n := fun i => (r i).count
  let Δ := Γ.bindFin n
  have z := Num.finIndex Γ n
  have b := h.data.base.liftFin n
  have u := hx.liftFin n
  let P := fun i : Σ i, Fin (n i) => i.2.val < (x i.1).length
  apply cases_word (P := P) (Marks.below z (Elimination.count u))
  · let e := @Subtype.val _ P
    apply ((b.reindex e).get (l := fun i => x i.val.1) (u.reindex e)
      (fun i => ⟨i.val.2.val,i.property⟩) (z.reindex e)).congr
    intro i
    dsimp only [dom,Function.comp_apply,e]
    rw [rect_column,pad,dite_eq_left (show i.val.2.val < (x i.val.1).length from i.property)]
  apply ((Elimination.zero_row _ b.width).reindex (@Subtype.val _ (fun i => ¬ P i))).congr
  intro i
  dsimp only [dom,Function.comp_apply]
  rw [rect_column,pad,dite_eq_right (show ¬ i.val.2.val < (x i.val.1).length from i.property)]

end Read
end Rows
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
