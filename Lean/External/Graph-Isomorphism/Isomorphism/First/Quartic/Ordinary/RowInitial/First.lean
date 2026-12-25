module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowInitial.Play

@[expose] public section

/-!
# A single physical program for all initial first-layer comparisons

The transcript is used only to specify the answer. At each iteration
the formula receives the wire and the already received prefix of
replies. The compiled routine preserves the caller's saved record.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison.Initial

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open Layers

open GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.Faithful.Linked
open RowFocus

variable {t : Raised.Plan} {T : ∀ d, 5 ≤ d → Tables.Reduction t.rates d}

def domain (T : ∀ d, 5 ≤ d → Tables.Reduction t.rates d) (z : Layers.Source) :=
  ∃ v : Visit t, v.U.S.tables = T v.d v.hd ∧ v.recorded = z

theorem next (compute : TableRAM.EnumerationComputes T Timing.work) :
    Source.NextWide (domain (t := t) T) := by
  intro α Γ x pre rem real split hd _ hw hv saved
  choose v actual eq using fun i => real i
  have h : Rows.Measured Γ (fun i => (v i).x) := Rows.Measured.read
    (hd.congr (fun i => congrArg Layers.Source.d (eq i).symm))
    (hw.congr (fun i => congrArg (fun u : Layers.Source => Timing.work u.d) (eq i).symm))
    (hv.congr (fun i => (congrArg Layers.Source.v (eq i).symm).trans (v i).payload))
    (fun i => (v i).entry.positive) (fun i => (v i).hp) heightOperations
  have run := Visit.play heightOperations compute v actual h
  have log := fun i => (split i).trans (congrArg Layers.Source.log (eq i).symm)
  exact (run.next pre rem log saved).congr fun i =>
    congrArg (fun u : Layers.Source => event u.answer (rem i)) (eq i)

theorem first (compute : TableRAM.EnumerationComputes T Timing.work) (m : ℕ) (layer : Routine) :
    ∃ r : Routine, ∀ {d e k N : ℕ} {hd : 5 ≤ d} {U : Installation t e hd k}
      (a : Invocation U) (y : Mixed.Ticket a.R e) (c : Controller),
      U.S.tables = T d hd → c.layers = layer → a.credit ≤ N → FrameTable.Pointwise y.frame →
      (a.site y).VisibleLayers m visibleFormat c N →
      ∀ w, Remaining.rows w ∈ (a.site y).path →
        Start (Early.plan (a.site y) w) r m (c.layers.fee N) N := by
  obtain ⟨r,hr⟩ := compile (next (t := t) compute) m (price_poly t layer)
  refine ⟨r,?_⟩
  intro d e k N hd U a y c he hc hN hp hv w hw
  subst layer
  apply hr (Early.plan (a.site y) w) _ N
  · exact ⟨⟨d,hd,e,k,U,a,y,hp,w⟩,he,rfl⟩
  · rfl
  · exact (by decide : 1 ≤ 2).trans (a.two hN)
  exact a.comparisonPrice y hN hv w hw

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Initial

