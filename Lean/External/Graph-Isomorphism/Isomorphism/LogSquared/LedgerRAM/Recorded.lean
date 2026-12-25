module

public import Isomorphism.LogSquared.LedgerRAM.Alignment

@[expose] public section

/-! # Exact endpoint and chief data in the charged ledger -/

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
set_option maxRecDepth 5600
set_option maxHeartbeats 1500000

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

abbrev ledger := Central.Survey.run main r u.M u.hs u.hn
abbrev result := Central.Survey.last (ledger main r u)

theorem result_eq : last main r u = result main r u :=
  (agree main r u u.M.dimension (start u)
    (by change u.M.action.weight ≤ u.M.dimension; rw [u.M.dimension_eq]; exact u.M.action.weight_le)).1

theorem terminal_series : Settled (ledger main r u).series :=
  (agree main r u u.M.dimension (start u)
    (by change u.M.action.weight ≤ u.M.dimension; rw [u.M.dimension_eq]; exact u.M.action.weight_le)).2

variable {ix : α → ℕ} {v : ∀ i, Leaf (ix i)} (h : ScanInput Γ v)
include h

theorem recordLedger : Recorded Γ (fun i => (v i).u) (fun i => result main r (v i)) := by
  have q := scanProjection main r h
  simp_rw [result_eq] at q
  exact q

theorem readLedger :
    ChiefScan.Survey Γ (M := fun i => (result main r (v i)).child)
      (fun i => (v i).u.comp (result main r (v i)).embed) (fun i => (ledger main r (v i)).series) :=
  survey (recordLedger main r h).child (fun i => (v i).view.child (result main r (v i)))
    ChiefScan.refine (fun i => (ledger main r (v i)).series) (fun i => terminal_series main r (v i))

end Survey

end GI.LogSquared.CentralRAM
end
