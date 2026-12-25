module

public import Isomorphism.LogSquared.FrameRAM.Cascade

@[expose] public section

/-! # Composition under arbitrary extra ports -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
variable {s t : α → Script} {y z : α → Bits}

theorem weaken (h : Stage Γ s y) (e : ∀ i, s i = t i) (w : ∀ i, y i = z i) : Stage Γ t z := by
  rw [← funext e,← funext w]
  exact h

theorem reduce {β : Type} {Δ : Formula.Context β} {e : β → α}
    (u : Inclusion Γ Δ e) (hy : Word Δ (y ∘ e)) (h : Stage (Γ.adjoin y) s z) :
    Stage Δ (s ∘ e) (z ∘ e) := by
  intro γ Ω g j η f w v b pre hw
  let X := y ∘ e ∘ g ∘ f
  have k : Inclusion (Γ.adjoin y) ((Ω.reindex f).adjoin X) (e ∘ g ∘ f) :=
    ⟨Option.map (j.port ∘ u.port),by
      rintro (_|i) t
      · rfl
      exact (j.value (u.port i) (f t)).trans (u.value i (g (f t)))⟩
  apply ((hy.weaken j).reindex f).letWord
  exact h k id pre (hw.pull id some (fun _ _ => rfl))

theorem bind (h : Stage Γ s y) (u : Stage (Γ.adjoin y) t z) :
    Stage Γ (fun i => s i ++ t i) z := by
  intro β Δ e inc
  apply Plays.bind (h inc) (r := t ∘ e)
  intro γ f w
  have k : Stage (Δ.reindex f) (t ∘ e ∘ f) (z ∘ e ∘ f) := reduce (Δ := Δ.reindex f) (e := e ∘ f)
    ⟨inc.port,fun i t => inc.value i (f t)⟩ w u
  exact k (Δ := Δ.reindex f) (e := id) ⟨id,fun _ _ => rfl⟩

theorem split {P : α → Prop} [DecidablePred P] (hp : Num Γ (fun i => bit (P i)))
    (yes : Stage (Γ.reindex (@Subtype.val α P)) (fun i => s i.val) (fun i => y i.val))
    (no : Stage (Γ.reindex (@Subtype.val α (fun i => ¬P i))) (fun i => s i.val) (fun i => y i.val)) :
    Stage Γ s y := by
  intro β Δ e inc
  apply Plays.cases (P := fun i => P (e i)) (hp.weaken inc)
  · exact yes (e := fun i : {i // P (e i)} => ⟨e i.val,i.property⟩)
      ⟨inc.port,fun t i => inc.value t i.val⟩
  exact no (e := fun i : {i // ¬ P (e i)} => ⟨e i.val,i.property⟩)
    ⟨inc.port,fun t i => inc.value t i.val⟩

theorem ask {t : α → Ticket} (f : α → Policy)
    (h : Word Γ (fun i => (t i).arg)) :
    Stage Γ (fun i => dialogue (f i) [t i]) (fun i => answer (f i) (t i)) := by
  intro β Δ e inc
  exact Plays.ask ((Word.bit Δ true).append (h.weaken inc)) _
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
