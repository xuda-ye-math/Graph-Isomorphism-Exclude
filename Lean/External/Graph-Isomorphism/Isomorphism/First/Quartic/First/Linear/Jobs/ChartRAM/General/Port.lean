module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.General.Stage

@[expose] public section

/-!
# A table port with its canonical equality test

The pairs are represented by a faithful action. The equality
test on the source group can therefore be chosen internally.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Quartic.OrdinaryRAM.Regular

open GI.Quartic.OrdinaryRAM.Regular.RowFocus (Port Ports)
open GI.Bound

namespace General

namespace Joint

open GI.Faithful.Linked
open GI.RAM.Quartic.Focus

variable {r : Tables.Rates} {m s k n a : ℕ} {p : GI.Bound.Monomial} {G Q : Type}
    [Group G] [Group Q]
    (x : Port r) (D : Paired x.d m s k n G Q)
    (H : D.FocusOptions x.F x.c r p a) (ok : D.test = true) (v : Perm n)

def program : x.Program (Option (GeneratorCoset G)) :=
  letI := D.faithful.decidableEq
  D.focusDispatch x.T H ok 1 v

section

variable {α : Type} {Γ : Context α} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    {m s k n a : α → ℕ} {p : α → GI.Bound.Monomial} {G Q : α → Type}
    [∀ i, Group (G i)] [∀ i, Group (Q i)]
    (x : α → Port r) (ports : Ports Γ x T)
    (D : ∀ i, Paired (x i).d (m i) (s i) (k i) (n i) (G i) (Q i))
    (H : ∀ i, (D i).FocusOptions (x i).F (x i).c r (p i) (a i))
    (ok : ∀ i, (D i).test = true) (v : ∀ i, Perm (n i))
include ports

theorem run (data : PairData Γ D) (hn : Num Γ n) (hv : Scan.Table Γ v) :
    Plays Γ (fun i => (x i).log (program (x i) (D i) (H i) (ok i) (v i)))
      (fun i => reply (D i).cover ((x i).output (program (x i) (D i) (H i) (ok i) (v i)))) := by
  let : ∀ i, DecidableEq (G i) := fun i => (D i).faithful.decidableEq
  exact RowFocus.dispatch x ports D H ok (fun _ => 1) v data (Scan.Table.identity hn) hv

end
end Joint
end General
end GI.Quartic.Large.Linear.Jobs.ChartRAM

