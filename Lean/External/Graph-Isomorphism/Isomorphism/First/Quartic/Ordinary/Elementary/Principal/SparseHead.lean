module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.SparseResult

@[expose] public section

/-!
# End-to-end replay of the marked sparse scan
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

namespace Origin

variable (z : Origin) (d : Delivery z.toSource)

abbrev extra : Script :=
  ((z.pick (z.firstRow d)).map (fun c => z.secondLog d c.1)).getD []

theorem head_split :
    d.trace z.headStage = z.firstLog d ++ z.extra d := by
  unfold extra
  cases h : z.pick (z.firstRow d) with
  | none => exact (z.head_fail d h).1.trans (List.append_nil _).symm
  | some c => exact (z.head_ok d c h).1

end Origin

namespace Seen

variable {α : Type} {Γ : Formula.Context α} {u : α → Origin}
    (h : Seen Γ u) (d : ∀ i, Delivery (u i).toSource)

include h

theorem playSecond (first : Record Γ (fun i => (u i).toSource) (fun i => (u i).firstRow (d i)))
    (c : ∀ i, (u i).Pivot) (hc : ∀ i, (u i).pick ((u i).firstRow (d i)) = some (c i)) :
    Plays Γ (fun i => (u i).extra (d i))
      (fun i => (u i).resultPacket ((d i).result (u i).headStage)) := by
  have played := h.playFrame d (fun i => (c i).1) (first.selected c hc)
  have run : Plays Γ (fun i => (u i).secondLog (d i) (c i).1)
      (fun i => (u i).resultPacket ((u i).finish (d i) (c i))) := by
    apply played.finish
    intro β e matrix
    let second : Cells (Γ.reindex e) (fun z => (u (e z)).toSource)
        (fun z => (u (e z)).pad (d (e z)) (c (e z)).1) :=
      ⟨h.data.pull e id (fun _ _ => rfl),matrix⟩
    exact (first.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).recover
      second (fun z => c (e z)) (fun z => hc (e z))
      (fun z => (u (e z)).pad_blank (d (e z)) _)
  apply run.congr
  · intro i
    rw [Origin.extra,hc i]
    rfl
  · exact fun i => congrArg (u i).resultPacket ((u i).head_ok (d i) (c i) (hc i)).2.symm

theorem playHead :
    Plays Γ (fun i => (d i).trace (u i).headStage)
      (fun i => (u i).resultPacket ((d i).result (u i).headStage)) := by
  apply Plays.congr (l := fun i => (u i).firstLog (d i) ++ (u i).extra (d i))
    _ (fun i => ((u i).head_split (d i)).symm) (fun _ => rfl)
  apply (h.playRow d).bind
  intro β e row
  let first : Record (Γ.reindex e) (fun z => (u (e z)).toSource)
      (fun z => (u (e z)).firstRow (d (e z))) :=
    ⟨h.data.pull e id (fun _ _ => rfl),row⟩
  apply Plays.option first.empty
  · intro γ f he
    apply (Plays.done (Word.bit _ false)).congr
    · intro z
      rw [Origin.extra,he z]
      rfl
    · intro z
      rw [((u (e (f z))).head_fail (d (e (f z))) (he z)).2]
      rfl
  · intro γ f c hc
    exact (h.pull (Δ := (Γ.reindex e).reindex f) (e ∘ f) id (fun _ _ => rfl)).playSecond
      (fun z => d (e (f z))) (first.pull f id (fun _ _ => rfl)) c hc

end Seen

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
