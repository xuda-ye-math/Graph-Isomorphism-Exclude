module

public import Isomorphism.LogSquared.FrameRAM.ScheduleSaved

@[expose] public section

/-! # Collect a certified list directly from the answer stream in a bounded loop -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks
namespace Schedule


variable {X Y : α → Type} {T : ∀ i, X i → Type}
    (save : ∀ i q, T i q → Y i) (xs : ∀ i, List (X i))
    (v : ∀ i, X i → Bits) (w : ∀ i, Y i → Bits)

theorem collect (hv : Archive.Visible Γ v xs)
    (hr : ∃ r : ∀ z : Σ i, Fin (xs i).length, T z.1 ((xs z.1).get z.2),
      Word (Γ.bindFin fun i => (xs i).length)
        (fun z => w z.1 (save z.1 _ (r z)))) :
    ∃ t : ∀ i, Query.Saved (save i) id (xs i),
      Archive.Visible Γ (fun i a => Replay.wrap (v i a.1) ++ w i a.2)
        (fun i => (t i).data) := by
  obtain ⟨r,hw⟩ := hr
  exact ⟨fun i => saved (save i) (xs i) (fun j => r ⟨i,j⟩),
    stored save xs (fun i j => r ⟨i,j⟩) v w hv hw⟩

end Schedule

end GI.LogSquared.FrameRAM
end
