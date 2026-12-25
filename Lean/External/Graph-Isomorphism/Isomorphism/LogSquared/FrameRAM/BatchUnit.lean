module

public import Isomorphism.LogSquared.FrameRAM.BatchSpan
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Solver
public import GIReduce.Position.Batches.PrimeCorrection

@[expose] public section

/-! # Read the two-copy unit test even for a nonfaithful coefficient action -/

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

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

variable (v : Node)

abbrev reversed := v.scalarBasis.map (opLinearEquiv v.Z)

def alignment (s t : List v.V) : UnitRAM.Job where
  p := v.p
  A := v.Cᵐᵒᵖ
  V := v.V
  m := v.B.m * v.B.e
  n := v.B.n * v.B.e
  a := v.reversed
  b := v.native
  ρ := GI.Position.Batches.Context.coeffAction v.Z v.C v.V
  rs := expand v.B.field s
  ts := expand v.B.field t

theorem Data.alignment (h : Data Γ a) (c : Nonunit.Visible Γ (fun i => (a i).scalarBasis))
    (s t : ∀ i, List (a i).V)
    (hs : Word Γ (fun i => Elimination.rows (a i).tape.tests (s i)))
    (ht : Word Γ (fun i => Elimination.rows (a i).tape.tests (t i))) :
    UnitRAM.Input Γ (fun i => (a i).alignment (s i) (t i)) := by
  have co := BasisRAM.opposite c
  refine ⟨co,h.n.mul h.field.size,h.scalar.expand hs,h.scalar.expand ht,?_⟩
  intro β Δ e k he u x hu hx
  have inc : Inclusion Γ Δ e := ⟨k,he⟩
  exact (h.pull inc).actValue (fun i => (u i).unop) x
    (hu.congr fun i => BasisRAM.unop_vector (a (e i)).scalarBasis (u i)) hx

end Node

end GI.LogSquared.FrameRAM
end
