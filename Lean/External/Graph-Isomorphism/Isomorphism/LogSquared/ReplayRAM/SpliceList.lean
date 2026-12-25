module

public import Isomorphism.LogSquared.ReplayRAM.SpliceApply

@[expose] public section

/-! # Replace a dependent list of calls by their chronological scripts -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Splice


variable {α : Type} {Γ : Formula.Context α} {u : α → Bits}
    {Q : α → Type} (l : ∀ i, List (Q i)) (w : ∀ i, Q i → Bits × Bits)
    (s : ∀ i, Q i → Script)

theorem useAll {m n : α → ℕ} (hm : Num Γ m) (hn : Num Γ n)
    (size : ∀ i, (u i).length ≤ m i)
    (rows : ∀ i, ∀ z ∈ l i, (w i z).1.length+1 ≤ m i ∧ (w i z).2.length ≤ m i)
    (count : ∀ i, (l i).length ≤ n i)
    (root : ∀ {β : Type} {Δ : Formula.Context β} {g : β → α}, Inclusion Γ Δ g →
      Plays Δ (fun i => (l (g i)).map (w (g i))) (fun i => u (g i)))
    (step : ∀ {β : Type} {Δ : Formula.Context β} {g : β → α}, Inclusion Γ Δ g →
      ∀ z : ∀ i, Q (g i), (∀ i, z i ∈ l (g i)) → Word Δ (fun i => (w (g i) (z i)).1) →
        Plays Δ (fun i => s (g i) (z i)) (fun i => (w (g i) (z i)).2)) :
    Plays Γ (fun i => (l i).flatMap (s i)) u := by
  let z := fun i y => Item.mk (w i y) (s i y)
  let d := fun i => (l i).map (z i)
  have hr : Root Γ d u := by
    intro β Δ g inc
    simp only [d,List.map_map]
    exact root inc
  have hc : ChildRead Γ d := by
    intro β Δ g inc a ha input
    choose t ht e using fun i => List.mem_map.mp (ha i)
    have aux := step inc t ht (input.congr (fun i => congrArg (fun r => r.cell.1) (e i).symm))
    exact aux.congr (fun i => congrArg Item.inner (e i))
      (fun i => congrArg (fun r => r.cell.2) (e i))
  have play := inlineAll hr hc hm hn size (by
    intro i a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    exact rows i y hy) (by simpa only [d,List.length_map] using count)
  refine play.congr (fun i => ?_) (fun _ => rfl)
  unfold d
  rw [List.flatMap_map]

end Splice

end GI.LogSquared.Replay
end
