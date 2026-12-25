module

public import Isomorphism.LogSquared.FrameRAM.RadicalStep

@[expose] public section

/-! # On a failed approximation all later answers stay empty -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open Blocks Blocks.Sections
namespace RadicalPass

variable {a : α → Job} {b : α → ℕ}

theorem Access.pull (h : Access Γ a b) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Access Δ (a ∘ e) (b ∘ e) := by
  intro γ Ω f j
  exact h (e := e ∘ f) ⟨j.port ∘ inc.port,fun k z =>
    (j.value (inc.port k) z).trans (inc.value k (f z))⟩

open scoped _root_.Classical

theorem advance (hn : Num Γ (fun i => (a i).n)) (service : Access Γ a b)
    (j : ∀ i, Fin (a i).limit) (q : ∀ i, (a i).State (j i).val)
    (hj : Num Γ (fun i => (j i).val)) (hq : Word Γ (fun i => (a i).put (j i).val (q i))) :
    ∃ r : ∀ i, (a i).Visit (b i) (j i) (q i),
      Word Γ (fun i => (a i).put ((j i).val+1) (r i).after) := by
  let e := @Subtype.val α (fun i => (q i).answer ≠ none)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  obtain ⟨r,hr⟩ := progress (hn.weaken inc) (service.pull inc)
    (fun i => j (e i)) (fun i => q (e i)) (hj.weaken inc) (hq.weaken inc) (fun i => i.property)
  let z : ∀ i, (a i).Visit (b i) (j i) (q i) := fun i =>
    if h : (q i).answer = none then (a i).skip (b i) (j i) (q i) h else r ⟨i,h⟩
  refine ⟨z,cases_word (P := fun i => (q i).answer = none)
    (Solvable.absent (fun i => (a i).act) (fun i => (q i).answer) hq) ?_ ?_⟩
  · apply (Word.bit _ false).congr
    intro i
    rw [show z i.val = _ from dite_eq_left i.property]
    rfl
  · apply hr.congr
    intro i
    rw [show z i.val = _ from dite_eq_right i.property]

end RadicalPass

end GI.LogSquared.FrameRAM
end
