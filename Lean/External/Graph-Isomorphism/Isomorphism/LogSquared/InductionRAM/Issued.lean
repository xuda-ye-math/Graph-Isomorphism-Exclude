module

public import Isomorphism.LogSquared.InductionRAM.Array
public import Isomorphism.LogSquared.InductionRAM.Exact
public import Isomorphism.LogSquared.DigitRAM.MatrixPlay

@[expose] public section

/-! # Reading the complete induced transporter on the original action -/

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
    (v w : u.M.V)

def calls := batch main r u K cv pol o v w ++ (outerJob main r u K cv pol o v w).log K

variable (K : Cyclic.Block) (cv : CoverFacts) (pol : PolarFacts)
    {z : α → Leaf j} (oz : ∀ i, Origin (z i)) (h : reading Γ z) (f : Renders)
    (v w : ∀ i, (z i).M.V) (hv : Word Γ (fun i => vector (z i) (v i)))
    (hw : Word Γ (fun i => vector (z i) (w i)))

include h in
theorem readImages : PermList Γ (fun i => (z i).M.gens.map
    ((outerJob main r (z i) K cv pol (oz i) (v i) (w i)).act.comp (induce (last main r (z i))))) := by
  let l := fun i => (z i).M.gens
  let n := fun i => (l i).length
  let m := fun t : Σ i, Fin (n i) => (last main r (z t.1)).reps.length
  let a := fun i => ⇑(z i).u
  let g := fun t : Σ i, Fin (n i) => (l t.1).get t.2
  have b := Atom.Probe.entries (l := l) (f := a) h.data.perms h.data.degree
  have q := (projected main r h).liftFin n
  have o := Induced.outer (h.data.liftFin n) (fun t => (z t.1).view) q g b
  have t := GI.RAM.ShortRead.row_table (Γ := Γ.bindFin n)
    (fun s => (base main r (z s.1)).R)
    (fun s => induce (last main r (z s.1)) (g s)) (h.data.degree.liftFin n)
    ((countRows main r h).liftFin n)
    ⟨o,Induced.route ((h.data.liftFin n).liftFin m) (fun s => (z s.1.1).view)
      (q.liftFin m) Sigma.snd (Num.finIndex (Γ.bindFin n) m) (fun s => g s.1) (b.liftFin m)⟩
  exact Atom.Probe.mapTables (l := l)
    (fun i => ⇑((outerJob main r (z i) K cv pol (oz i) (v i) (w i)).act.comp
      (induce (last main r (z i)))))
    (Atom.Probe.count (l := l) (f := a) h.data.perms) t

include h f hv hw in
theorem outerPlayed : Plays Γ (fun i => calls main r (z i) K cv pol (oz i) (v i) (w i))
    (fun i => Solvable.reply (z i).u
      ((outerJob main r (z i) K cv pol (oz i) (v i) (w i)).answer K)) := by
  let y := fun i => outerJob main r (z i) K cv pol (oz i) (v i) (w i)
  apply (readBatch main r K cv pol oz h f v w hv hw).bind (r := fun i => (y i).log K)
  intro β e hc
  have a : MatrixJob.Layout (Γ.reindex e) (fun i => y (e i)) :=
    ⟨base_read main r (h.change (Δ := Γ.reindex e) e id (fun _ _ => rfl)),h.data.degree.reindex e,(countRows main r h).reindex e,
      h.data.perms.reindex e,(readImages main r K cv pol oz h v w).reindex e,hc⟩
  exact a.played K

end Survey
end GI.LogSquared.CentralRAM
end
