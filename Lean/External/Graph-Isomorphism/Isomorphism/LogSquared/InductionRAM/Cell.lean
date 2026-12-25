module

public import Isomorphism.LogSquared.InductionRAM.Chart

@[expose] public section

/-! # Arbitrary pairs in the child module, including zero vectors -/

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

open GI.RAM.First.Quartic.Inflation.Affine.Induced
open GI.LogSquared.ProjectionRAM.ModuleStep (Budget)
variable (K : Cyclic.Block) (cv : CoverFacts) (pol : PolarFacts) (o : Origin u)
    (v w : (leaf main r u).M.V)

open scoped _root_.Classical in
def cell : Script × (leaf main r u).M.Clipped :=
  if h : v = 0 ∨ w = 0 then
    ([],shortCut (leaf main r u).M v w)
  else
    let x : (leaf main r u).M.VectorPair := ⟨v,w,(not_or.mp h).1,(not_or.mp h).2⟩
    (script main r u K cv pol o x,child main r u K cv pol o x)

theorem cell_exact : answers (cell main r u K cv pol o v w).2.data =
    {g | (leaf main r u).M.action.act g v = w} := by
  rw [cell]
  split
  next h =>
    have e := (leaf main r u).M.onePair_exact v w (fun _ => none)
      (by rw [singular _ h]; intro q hq; contradiction)
    rw [singular _ h] at e
    exact e
  next h =>
    dsimp only [child]
    exact (correct main r u K cv pol o ⟨v,w,(not_or.mp h).1,(not_or.mp h).2⟩).1

theorem cell_priced :
    GI.LogSquared.ProjectionRAM.ModuleStep.Budget K (Base.width (index j)) 0 7 u.d u.N (cell main r u K cv pol o v w).1 := by
  rw [cell]
  split
  · exact GI.LogSquared.ProjectionRAM.ModuleStep.Budget.empty
  next h => exact priced main r u cv pol o ⟨v,w,(not_or.mp h).1,(not_or.mp h).2⟩ K

theorem cell_played {z : α → Leaf j} (oz : ∀ i, Origin (z i)) (h : reading Γ z) (f : Renders)
    (a b : ∀ i, (leaf main r (z i)).M.V)
    (ha : Word Γ (fun i => vector (leaf main r (z i)) (a i)))
    (hb : Word Γ (fun i => vector (leaf main r (z i)) (b i))) :
    Plays Γ (fun i => (cell main r (z i) K cv pol (oz i) (a i) (b i)).1)
      (fun i => Solvable.reply (leaf main r (z i)).u
        (cell main r (z i) K cv pol (oz i) (a i) (b i)).2.data) := by
  let P := fun i => a i = 0 ∨ b i = 0
  let s := fun i => leaf main r (z i)
  apply Plays.cases (P := P) (anyZero (M := fun i => (s i).M) a b ha hb)
  · let e := @Subtype.val α P
    have t := shortReply (inputs main r h).data (fun i => (s i).view) a b ha hb
    apply (Plays.done (t.reindex e)).congr
    · intro i; rw [cell,dite_eq_left (show P (e i) from i.property)]
    intro i; rw [cell,dite_eq_left (show P (e i) from i.property)]; rfl
  let e := @Subtype.val α (fun i => ¬ P i)
  let q := fun i : {i // ¬ P i} => (⟨a (e i),b (e i),
    (not_or.mp i.property).1,(not_or.mp i.property).2⟩ : (s (e i)).M.VectorPair)
  apply (played main r K cv pol (fun i => oz (e i)) (h.change (Δ := Γ.reindex e) e id (fun _ _ => rfl)) f q
    (ha.reindex e) (hb.reindex e)).congr
  · intro i; rw [cell,dite_eq_right (show ¬ P (e i) from i.property)]
  intro i; rw [cell,dite_eq_right (show ¬ P (e i) from i.property)]

end Survey
end GI.LogSquared.CentralRAM
end
