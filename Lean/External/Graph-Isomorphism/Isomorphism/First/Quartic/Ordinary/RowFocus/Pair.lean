module

public import Isomorphism.First.Quartic.Ordinary.RowFocus.Dispatch
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Regions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Moving

@[expose] public section

/-!
# Focused dispatch from the unexpanded paired input

The common cover, its two side actions, the numbered top and the
incidence bits determine the complete physical comparison script.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowFocus

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers


variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    {m s k n a : α → ℕ} {p : α → GI.Bound.Monomial} {G Q : α → Type}
    [∀ i, Group (G i)] [∀ i, Group (Q i)] [∀ i, DecidableEq (G i)]
    (x : α → Port r) (ports : Ports Γ x T)
    (D : ∀ i, Paired (x i).d (m i) (s i) (k i) (n i) (G i) (Q i))
    (H : ∀ i, (D i).FocusOptions (x i).F (x i).c r (p i) (a i))
    (ok : ∀ i, (D i).test = true) (u v : ∀ i, Perm (n i))
include ports

theorem dispatch (data : PairData Γ D) (hu : Scan.Table Γ u) (hv : Scan.Table Γ v) :
    Plays Γ (fun i => (x i).log ((D i).focusDispatch (x i).T (H i) (ok i) (u i) (v i)))
      (fun i => Solvable.reply (D i).cover
        ((x i).output ((D i).focusDispatch (x i).T (H i) (ok i) (u i) (v i)))) :=
  dispatchRaw x ports D H ok u v (data.diagonal hu hv) data.regions data.partAction
    (data.control hu hv (fun i => (H i).classBound) (fun i => (H i).rows))

end GI.Quartic.OrdinaryRAM.Regular.RowFocus

