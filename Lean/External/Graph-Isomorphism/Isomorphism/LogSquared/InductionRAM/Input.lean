module

public import Isomorphism.LogSquared.DigitRAM.InnerRead

@[expose] public section

/-! # A uniform compact site for the restriction and its chart -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 800000

open GI.LogSquared.Central (Step Pack Exit)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Labels
variable {j : ℕ}
namespace Survey
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem)
open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.Vector.Affine.Frame.Chief (search Settled)
open scoped IsMulCommutative
variable (main : GI.CFSG) (r : ℕ) (u : Leaf j)

open GI.LogSquared.Models GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Source GI.Position.Batches GI.Tables
open scoped TensorProduct
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
open GI.LogSquared.DigitRAM GI.LogSquared.DigitRAM.Fiber
open GI.FiniteAlgebra.Transport
open GI.Quartic.OrdinaryRAM.Regular.Layers

def index (j : ℕ) := ScalarTable.cap j (132 + widthPower)

def site (x : (leaf main r u).M.VectorPair) : Site j r where
  u := leaf main r u
  A := B main r u
  x := x
  k := Listed.limit u.d u.N (index j)
  hd := Listed.degree_limit _ _ _
  ha := ScalarTable.packed_size (B main r u) (D main r u) (leaf main r u).h _

theorem degree : u.m ≤ u.N^6 := u.view.size.ge.trans u.h.degree

theorem readable {v : α → Leaf j} (h : reading Γ v)
    (x : ∀ i, (leaf main r (v i)).M.VectorPair)
    (ha : Word Γ (fun i => vector (leaf main r (v i)) (x i).source)) :
    Site.Shown Γ (fun i => site main r (v i) (x i)) := by
  have b := readNat (packet main r h)
  exact ⟨inputs main r h,b.1,b.2,ha⟩
variable (cv : CoverFacts) (pol : PolarFacts) (o : Origin u)
    (x : (leaf main r u).M.VectorPair)

def inner : MatrixJob j r :=
  (site main r u x).inner ((chart main r u cv pol o).input x)
    (ScalarTable.rows (leaf main r u).h (Table.rows _ _))

theorem solved (K : Cyclic.Block) :
    ((chart main r u cv pol o).input x).Good (Fintype.card u.P)
      ((inner main r u cv pol o x).answer K) :=
  (site main r u x).good _ _ (Table.visible (chart main r u cv pol o) x (B main r u)) K

theorem priced (K : Cyclic.Block) :
    GI.LogSquared.ProjectionRAM.ModuleStep.Budget K (Base.width (index j)) 0 7 u.d u.N
      ((inner main r u cv pol o x).log K) :=
  (inner main r u cv pol o x).priced K le_rfl (degree u)

end Survey
end GI.LogSquared.CentralRAM
end
