module

public import Isomorphism.LogSquared.LocalRAM.SweepPort

@[expose] public section

/-! # Compiling ordered batches of scripts, including empty and repeated requests -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

variable {α : Type} {Γ : Formula.Context α} {n m d : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)] {Q : α → Type} {A : ∀ i, Q i → Type}

theorem fill (hn : Num Γ n) (R : ∀ i, Numbered (d i) (m i) (G i))
    (call : ∀ i, Fin (n i) → Query (A i) (Option (GeneratorCoset (G i))))
    (f : ∀ i q, A i q) (io : ∀ i, Q i → Script)
    (h : Batch.Cells Γ (fun i j => ((call i j).requests (f i)).flatMap (io i))
      (fun i j => Solvable.reply (R i).action ((call i j).run (f i)))) :
    Plays Γ (fun i => ((Tables.Collect.fill none (call i) (List.finRange (n i))).requests
      (f i)).flatMap (io i)) (fun i => ((Payload.cosetCodec (m i)).option.vector (n i)).put
        (fun j => ((Tables.Collect.fill none (call i) (List.finRange (n i))).run (f i) j).map
          (GeneratorCoset.project (R i).action))) := by
  apply (Plays.vector hn h).congr
  · intro i
    rw [Tables.Collect.requests,List.flatMap_assoc]
  intro i
  simp only [Tables.Collect.at_index _ _ _ _ (List.mem_finRange _)]
  exact Batch.packed_codec (Payload.cosetCodec (m i)).option
    (fun j => ((call i j).run (f i)).map (GeneratorCoset.project (R i).action))

variable {x : α → Port}

theorem grid (hn : Num Γ n) (R : ∀ i, Numbered (d i) (m i) (G i))
    (call : ∀ i, Fin (n i) → Fin (n i) → (x i).Program (Answer (G i)))
    (h : Batch.Pairs Γ (fun i u t => (x i).log (call i u t))
      (fun i u t => Solvable.reply (R i).action ((x i).output (call i u t)))) :
    Plays Γ (fun i => (x i).log (Gather.grid (call i)))
      (fun i => Focus.grid (R i) ((x i).output (Gather.grid (call i)))) := by
  apply (Plays.square hn h).congr
  · intro i
    rw [Port.log,events,Gather.grid,Query.requests_bind,Query.requests,List.append_nil,
      Tables.Collect.requests,List.flatMap_assoc]
    rfl
  intro i
  rw [← Batch.packed_grid]
  simp only [Port.output,Gather.grid,Query.run_bind,Query.run,
    Tables.Collect.at_index _ _ _ _ (Tables.Layer.pairs_mem _ _)]

end GI.LogSquared.Wide.Wire.Sweep
end
