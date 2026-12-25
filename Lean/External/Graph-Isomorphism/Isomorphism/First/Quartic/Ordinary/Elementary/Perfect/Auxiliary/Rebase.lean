module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Readout
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Readout

@[expose] public section

/-!
# The normalized preliminary request

Read the left subgroup in the full and outer actions. Apply the
same two actions to the generated right coset. The common paired
normalization now produces the question and restores its answer
using one and the same pivot.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
include hw

variable (v : ∀ i, (u i).ChartCoset)
    (hv : Word Γ (fun i => ShortRead.Pullback.coset (u i).Cover.subtype (v i)))
include hv

theorem chartCoset : Word Γ (fun i => ShortRead.Pullback.coset (u i).exposedTop (v i)) := by
  obtain ⟨hg,hr⟩ := ShortRead.Pullback.parts (fun i => (u i).Cover.subtype) v (h.chartDegree hw) hv
  have hl := h.chartTops hw (fun i => (v i).generators) hg
  have hp := h.chartTop (fun i => (v i).rep) hr
  exact Principal.coset_word (fun i => (u i).exposedTop) v hl hp

theorem chartAddress :
    Principal.Address (fun i => (u i).Cover.subtype) (fun i => (u i).readout)
      (fun i => (u i).theta) (fun i => (u i).question (v i)) Γ :=
  ⟨h.chartDegree hw,h.basic.degree,h.oldSide hw,
    h.chartTops hw (fun i => (u i).oldSide) (h.oldSide hw),hv,h.chartCoset hw v hv⟩

theorem normalized :
    Word Γ (fun i => (u i).requestWord ((u i).normalized (v i))) :=
  (h.chartAddress hw v hv).request (fun i => (u i).Cover.subtype_injective)
    (fun i => (u i).Top.subtype_injective)

theorem restored (c : ∀ i, (u i).ChartAnswer)
    (hc : Word Γ (fun i => Jobs.response (u i).Cover.subtype (c i))) :
    Word Γ (fun i => Jobs.response (u i).Cover.subtype
      (((u i).question (v i)).restore (u i).theta ((u i).shifts (v i)) (c i))) :=
  (h.chartAddress hw v hv).restore (fun i => (u i).Cover.subtype_injective)
    (fun i => (u i).Top.subtype_injective) c hc

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
