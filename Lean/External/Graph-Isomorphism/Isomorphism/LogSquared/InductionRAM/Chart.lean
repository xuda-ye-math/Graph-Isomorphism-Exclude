module

public import Isomorphism.LogSquared.InductionRAM.Input
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Zero

@[expose] public section

/-! # The charged homogeneous service on the terminal child -/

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

variable (K : Cyclic.Block) (cv : CoverFacts) (pol : PolarFacts) (o : Origin u)
    (x : (leaf main r u).M.VectorPair)

abbrev book := inner main r u cv pol o x
def raw := (book main r u cv pol o x).answer K
def corrected := GI.Vector.Affine.Frame.Coordinate.finish (leaf main r u).hs x
  (raw main r u K cv pol o x)

theorem correct : x.Good (corrected main r u K cv pol o x) :=
  Table.good (chart main r u cv pol o) x _ (solved main r u cv pol o x K)

def child : (leaf main r u).M.Clipped :=
  ⟨corrected main r u K cv pol o x,(correct main r u K cv pol o x).2⟩

def script := (book main r u cv pol o x).log K

variable {v : α → Leaf j} (ov : ∀ i, Origin (v i)) (h : reading Γ v) (f : Renders)
    (q : ∀ i, (leaf main r (v i)).M.VectorPair)
    (ha : Word Γ (fun i => vector (leaf main r (v i)) (q i).source))
    (hb : Word Γ (fun i => vector (leaf main r (v i)) (q i).target))
include h f ha hb

theorem compared :
    Plays Γ (fun i => script main r (v i) K cv pol (ov i) (q i))
      (fun i => Solvable.reply (leaf main r (v i)).u
        (raw main r (v i) K cv pol (ov i) (q i))) := by
  have a := render main r cv pol ov h f q ha hb
  exact ((readable main r h q ha).layout
    (fun i => ScalarTable.rows (leaf main r (v i)).h
      (Table.rows (chart main r (v i) cv pol (ov i)) (q i))) a).played K

omit h f ha hb in
theorem projective :
    answers (raw main r u K cv pol o x) ⊆
      (leaf main r u).M.projectiveSet x.source x.target :=
  Table.projective (chart main r u cv pol o) x _ (solved main r u cv pol o x K)

omit h f ha hb in
theorem length (b : GeneratorCoset (leaf main r u).M.G)
    (hb : raw main r u K cv pol o x = some b) :
    b.generators.length ≤ Fintype.card u.P ^ 2 :=
  (solved main r u cv pol o x K).2 _ hb

theorem played :
    Plays Γ (fun i => script main r (v i) K cv pol (ov i) (q i))
      (fun i => Solvable.reply (leaf main r (v i)).u
        (child main r (v i) K cv pol (ov i) (q i)).data) := by
  apply (compared main r K cv pol ov h f q ha hb).finish
  intro β e hw
  let s := fun i => leaf main r (v (e i))
  have ht := inputs main r (h.change (Δ := Γ.reindex e) e id (fun _ _ => rfl))
  have out := Affine.Scalar.finish ht.data (fun i => (s i).view) (fun i => (s i).hs)
    (fun i => q (e i)) (ha.reindex e) (hb.reindex e)
    (fun i => raw main r (v (e i)) K cv pol (ov (e i)) (q (e i))) hw
    (fun i => projective main r (v (e i)) K cv pol (ov (e i)) (q (e i)))
    (fun i => length main r (v (e i)) K cv pol (ov (e i)) (q (e i)))
  apply out.congr
  intro i
  rfl

end Survey
end GI.LogSquared.CentralRAM
end
