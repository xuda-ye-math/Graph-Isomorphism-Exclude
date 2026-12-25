module

public import Isomorphism.SingleExponential.Auxiliary.History.Motion
public import Isomorphism.SingleExponential.Auxiliary.History.Restore

@[expose] public section

/-!
# Data for a strict restriction on the original site

A force supplies two subspace lists in common coordinates.
The record, both lists and the selected unit determine the
new ordered question and the subsequent restoration input.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open GI.Auxiliary.Common GI.Auxiliary.Common.Regular
attribute [local instance] GI.Auxiliary.Projection.Common.finite

structure Forced {α : Type} (Γ : Formula.Context α) (w : α → Site)
    (t : ∀ i, (w i).Prepared) (x : ∀ i, (t i).equation.Current)
    (s : ∀ i, (t i).equation.Forced (x i)) : Prop where
  input : Visible Γ w t
  data : Stored Γ w t (fun i => (x i).2)
  first : Word Γ (fun i => matrix (t i).first.common (s i).l)
  second : Word Γ (fun i => matrix (t i).first.common (s i).m)

namespace Forced

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {t : ∀ i, (w i).Prepared} {x : ∀ i, (t i).equation.Current}
    {s : ∀ i, (t i).equation.Forced (x i)} (h : Forced Γ w t x s)
include h

theorem reindex (e : β → α) :
    Forced (Γ.reindex e) (fun j => w (e j)) (fun j => t (e j))
      (fun j => x (e j)) (fun j => s (e j)) :=
  ⟨h.input.reindex e,h.data.reindex e,h.first.reindex e,h.second.reindex e⟩

theorem chart : HistoryRAM.Chart Γ (fun i => (t i).equation) x :=
  ⟨h.input.algebra,h.data.rows⟩

theorem choose : Word Γ (fun i => unitCode ((t i).equation.basis (x i)).2 (s i).choose) :=
  h.chart.choose s h.first h.second

theorem impose (u : ∀ i, (x i).1ˣ) (hu : ∀ i, (s i).choose = some (u i))
    (hw : Word Γ (fun i => vector ((t i).equation.basis (x i)).2 (u i).val)) :
    Request.Visible Γ w t (fun i => (s i).impose (u i) (hu i)) := by
  have a := h.chart.fixed s h.first
  have e := h.chart.map.apply (fun i => (u i).val) hw
  have d := h.chart.algebra
  have g := BasisRAM.inverse d (fun i => Window.embed (u i)) e
  exact ⟨h.input,a,a,e,d.mul _ _ h.data.target g,h.data.target⟩

end Forced

section

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {t : ∀ i, (w i).Prepared} {x : ∀ i, (t i).equation.Current}
    {s : ∀ i, (t i).equation.Forced (x i)}

theorem updated (u : ∀ i, (x i).1ˣ) (hu : ∀ i, (s i).choose = some (u i))
    (h : Request.Visible Γ w t (fun i => (s i).impose (u i) (hu i)))
    (v : ∀ i, ((s i).impose (u i) (hu i)).Pair)
    (a : Request.Output Γ w t (fun i => (s i).impose (u i) (hu i)) v) :
    Word Γ (fun i => (t i).saved ((s i).update (u i) (hu i) (v i))) :=
  Stored.word (w := w) (t := t) (u := fun i => ((s i).update (u i) (hu i) (v i)).2)
    ⟨h.a,a.target,a.first,a.second⟩

end

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
