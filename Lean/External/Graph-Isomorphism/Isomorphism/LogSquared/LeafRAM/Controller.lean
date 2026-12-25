module

public import Isomorphism.LogSquared.LeafRAM.Counts

@[expose] public section

/-! # Compiling a bounded transcript while keeping the caller's size -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame
open GI.LogSquared.Feedback

theorem controller {I : Type 1} {d W N : I → ℕ} {body out : I → Bits}
    {log : I → Script} {l : ℕ} {P : Program} {costs size : I → ℕ}
    (visible : ∀ {α : Type} {Γ : Formula.Context α} (x : α → I),
      Word Γ (fun i => expanded (d (x i)) (body (x i))) →
      Plays Γ (fun i => log (x i)) (fun i => out (x i)))
    (before : ∀ i, (header (d i) (body i)).length ≤ N i)
    (raw : ∀ i, (body i).length ≤ W i)
    (budget : Paid N d W)
    (count : Paid W d (fun i => (log i).length))
    (bound : Paid W d size) (price : Paid W d costs)
    (questions : ∀ i, ∀ z ∈ log i, z.1.length ≤ size i)
    (children : ∀ i, ∀ z ∈ log i, Charge P (l+1) (header (d i) z.1) z.2 (costs i)) :
    ∃ (p : Program) (a b : ℕ), ∀ i, RunsIn p (header (d i) (body i)) (out i)
      (LogSquaredBudget a b (N i) (d i)) := by
  let X := fun i => (⟨d i,body i,log i,out i⟩ : Deck)
  have tape := tape_bound (X := X) count bound price questions children
  have initial : Paid W d (fun i => (body i).length) := (Paid.input W d).mono raw
  have block := Feedback.install (X := X) (ok := fun y => ∃ i, X i = y)
    (Session.family_available d body log out visible)
    (fun i => ⟨i,rfl⟩) initial tape price children
  obtain ⟨Q,a,b,f⟩ := block
  obtain ⟨u,v,h⟩ := budget.change_size a b
  have hr : Implements l N d (fun i => header (d i) (body i)) out :=
    ⟨Q,u,v,fun i s hs hc => (f i s hs hc).mono (h i)⟩
  exact standalone hr before

end GI.LogSquared.Wide.Wire.LeafPlay
end
