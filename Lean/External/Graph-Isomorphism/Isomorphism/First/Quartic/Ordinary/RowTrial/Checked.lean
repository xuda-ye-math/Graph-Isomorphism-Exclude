module

public import Isomorphism.First.Quartic.Ordinary.RowFocus.Pair
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Test
public import GIReduce.Bound.Height.AlignedTables.Trial

@[expose] public section

/-!
# Checked paired calls in a late comparison

The test is computed from the actual paired input. A rejection has
no external query. A successful test uses the same implementation
and the same measure header as the first-layer comparison.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus

structure Setup (r : Tables.Rates) where
  port : Port r
  a : ℕ
  e : ℕ
  p : GI.Bound.Monomial
  job : Internal port.d
  frame : Frame job
  ord : ExceptionalOrder.{0} port.d a
  scope : port.F.Raised frame p e
  budget : Raised.Budget a p e r port.c port.j

namespace Setup

variable {r : Tables.Rates} (x : Setup r)
    {G Q : Type} [Group G] [Group Q] {m s k n : ℕ}
    (D : Linked.Paired x.port.d m s k n G Q) (data : D.Displayed x.frame x.a)
    (u v : Perm n)

abbrev ask := D.checked x.ord x.scope x.budget data x.port.T u v

theorem accepted (ok : D.test = true) :
    let := D.faithful.decidableEq
    x.ask D data u v =
      D.focusDispatch x.port.T (D.display_options x.ord x.scope x.budget data) ok u v := by
  rw [ask,Linked.Paired.checked,dite_eq_left ok]

theorem rejected (bad : ¬ D.test = true) :
    x.port.log (x.ask D data u v) = [] ∧
      Solvable.reply D.cover (x.port.output (x.ask D data u v)) = [false] := by
  rw [ask,Linked.Paired.checked,dite_eq_right bad]
  exact ⟨rfl,rfl⟩

abbrev solve {t : ℕ} (z : Trial x.frame x.a G t) :=
  z.solve x.ord x.scope x.budget x.port.T

end Setup

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} (x : α → Setup r)
    (ports : Ports Γ (fun i => (x i).port) T)
    {G Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {m s k n : α → ℕ}
    (D : ∀ i, Linked.Paired (x i).port.d (m i) (s i) (k i) (n i) (G i) (Q i))
    (data : ∀ i, (D i).Displayed (x i).frame (x i).a)
    (u v : ∀ i, Perm (n i))
    (h : PairData Γ D) (hu : Scan.Table Γ u) (hv : Scan.Table Γ v)
include ports h hu hv

theorem checked :
    Plays Γ (fun i => (x i).port.log ((x i).ask (D i) (data i) (u i) (v i)))
      (fun i => Solvable.reply (D i).cover
        ((x i).port.output ((x i).ask (D i) (data i) (u i) (v i)))) := by
  apply Plays.cases h.test
  · let e := @Subtype.val α (fun i => (D i).test = true)
    let := fun i => (D (e i)).faithful.decidableEq
    have go := RowFocus.dispatch (fun i => (x (e i)).port) (ports.reindex e)
      (fun i => D (e i)) (fun i => (D (e i)).display_options
        (x (e i)).ord (x (e i)).scope (x (e i)).budget (data (e i)))
      (fun i => i.property) (fun i => u (e i)) (fun i => v (e i))
      (h.reindex e) (hu.reindex e) (hv.reindex e)
    apply go.congr
    · intro i
      rw [(x i.val).accepted (D i.val) (data i.val) (u i.val) (v i.val) i.property]
    intro i
    rw [(x i.val).accepted (D i.val) (data i.val) (u i.val) (v i.val) i.property]
  apply (Plays.done (Word.bit _ false)).congr
  · exact fun i => ((x i.val).rejected (D i.val) (data i.val) (u i.val) (v i.val) i.property).1.symm
  exact fun i => ((x i.val).rejected (D i.val) (data i.val) (u i.val) (v i.val) i.property).2.symm

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

