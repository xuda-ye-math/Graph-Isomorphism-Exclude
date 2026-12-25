module

public import Isomorphism.First.Enumeration.Table.Computes
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Stamped

@[expose] public section

/-!
# Replay of the complete marked linear controller
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open Layers

namespace Seen

variable {α : Type} {Γ : Formula.Context α} {u : α → Origin}
    (h : Seen Γ u) (d : ∀ i, Delivery (u i).toSource)

include h

variable {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (good : TableRAM.EnumerationComputes T Timing.work)
    (rate : ∀ i, (u i).a.t.rates = r)
    (actual : ∀ i, HEq (u i).a.S.tables (T (u i).a.d (u i).a.hd))
    (hd : Num Γ (fun i => (u i).a.d)) (hw : Num Γ (fun i => Timing.work (u i).a.d))
    (hf : ∀ i, (u i).ShortValid)

include good rate actual hd hw hf

variable (hc : ∀ i, (u i).MarkedCorrect (d i))

include hc

theorem playRemaining
    (result : Word Γ (fun i => (u i).resultPacket ((d i).result (u i).headStage))) :
    Plays Γ (fun i => (d i).trace ((u i).remaining (d i)))
      (fun i => (d i).output ((u i).remaining (d i))) := by
  have test := emptyBit (z := fun i => (d i).result (u i).headStage)
    (fun i => (u i).resultPacket) result (fun _ => rfl) (fun _ _ => rfl)
  apply Plays.option test
  · intro β e he
    apply (Plays.done (Word.bit (Γ.reindex e) false)).congr
    · intro j
      rw [Origin.remaining,he j]
      rfl
    · intro j
      rw [Origin.remaining,he j]
      rfl
  · intro β e w he
    have grid : Cells (Γ.reindex e) (fun j => (u (e j)).toSource) w := by
      refine ⟨h.data.pull e id (fun _ _ => rfl),?_⟩
      apply ((result.reindex e).drop (Num.const _ 1)).congr
      intro j
      dsimp only [Function.comp_apply]
      rw [he j]
      rfl
    have run := grid.playTail (fun j => d (e j))
      (fun j => (u (e j)).scan_short _ _ (he j)) good (fun j => rate (e j))
      (fun j => actual (e j)) (hd.reindex e) (hw.reindex e) (fun j => hf (e j))
      (fun j => (u (e j)).scan_checked _ (hc (e j)) _ (he j))
    apply run.congr
    · intro j
      rw [Origin.remaining,he j]
    · intro j
      rw [Origin.remaining,he j]

theorem playStamped :
    Plays Γ (fun i => (d i).trace (u i).program) (fun i => (u i).answer (d i)) := by
  apply Plays.congr (l := fun i => (d i).trace (u i).headStage ++
      (d i).trace ((u i).remaining (d i)))
    (u := fun i => (d i).output ((u i).remaining (d i)))
    _ (fun i => ((u i).trace (d i)).symm) (fun i => ((u i).output (d i)).symm)
  apply (h.playHead d).bind
  intro β e result
  exact (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).playRemaining
    (fun j => d (e j)) good (fun j => rate (e j)) (fun j => actual (e j))
    (hd.reindex e) (hw.reindex e) (fun j => hf (e j)) (fun j => hc (e j)) result

end Seen

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
