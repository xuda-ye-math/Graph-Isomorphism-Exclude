module

public import Isomorphism.LogSquared.DigitRAM.MatrixJob

@[expose] public section

/-! # Charging no calls on a failed assignment or an empty table -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM.Fiber
open GI.Vector.Affine GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Faithful
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Vector.Affine.Frame.Coordinate
open GI.LogSquared.ScalarTable
variable {p d r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (A : Central.Pack N.initial Chief.tablePower r)
    (hs : N.action.Simple) (x : N.VectorPair)
set_option maxRecDepth 3500
set_option maxHeartbeats 700000

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}

open GI.LogSquared.Wide.Change GI.LogSquared.ProjectionRAM
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.QuarticProjection.Inflation.Chief (outer)
open GI.RAM.QuarticProjection.Listed.Anchor (local_table)
open GI.RAM.First.Quartic.LabelScheme
open GI.Quartic.Large.Linear

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}

open GI.LogSquared.Wide.Change GI.LogSquared.ProjectionRAM
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.QuarticProjection.Inflation.Chief (outer)
open GI.RAM.QuarticProjection.Listed.Anchor (local_table)
open GI.RAM.First.Quartic.LabelScheme
open GI.Quartic.Large.Linear

open GI.Tables
namespace MatrixJob

variable (y : MatrixJob j r) (K : Cyclic.Block)

def run : Script × Tables.Answer y.G :=
  if hp : 1 ≤ y.t.rows then
    match h : y.t.find with
    | none => ([],none)
    | some _ => ((y.trial hp (y.t.success h)).log K,y.result hp (y.t.success h) K)
  else ([],some (Tables.Input.whole y.R))

def answer := Tables.shrink y.R (y.run K).2
abbrev log := (y.run K).1

theorem short : Compact y.m (y.answer K) := shrink_compact _ _

theorem correct (hy : y.Valid) : (GeneratorCoset.interpret (y.answer K)).solutions = y.target := by
  rw [answer,shrink_exact,run]
  split
  next hp =>
    split
    next h =>
      ext g
      refine iff_of_false id fun hg => ?_
      exact y.t.failure hy.rectangle h (y.f g).outer⁻¹ (fun i => ⟨_,hg i⟩)
    next h => exact y.exact hy hp _ K
  next hp =>
    ext g
    exact iff_of_true (Tables.Input.whole_mem y.R g)
      (fun i => by have := i.isLt; omega)

theorem priced {D N k : ℕ} (hd : y.s.k ≤ Listed.limit D N k) (hs : y.s.u.m ≤ N^6) :
    ModuleStep.Budget K (Base.width k) 0 7 D N (y.log K) := by
  rw [log,run]
  split
  next hp =>
    split
    · exact Budget.empty
    next h => exact (y.trial hp (y.t.success h)).cost K hd hs
  exact Budget.empty

end MatrixJob

end GI.LogSquared.DigitRAM.Fiber
end
