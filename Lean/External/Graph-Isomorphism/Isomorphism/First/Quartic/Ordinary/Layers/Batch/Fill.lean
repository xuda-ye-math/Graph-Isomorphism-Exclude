module

public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Square
public import GIReduce.Table.Collect
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Additive.Pull

@[expose] public section

/-!
# Collecting the numbered answers of a finite family

The list of requests is the ordered concatenation of the individual
scripts. The output uses the ordinary vector codec, since every index
occurs in the list and therefore has its own computed entry.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common GI.RAM.First.Image

open GI.Faithful GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α} {n m d : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)] {Q : α → Type} {A : ∀ i, Q i → Type}

theorem Plays.fill (hn : Num Γ n) (R : ∀ i, Numbered (d i) (m i) (G i))
    (call : ∀ i, Fin (n i) → Query (A i) (Option (GeneratorCoset (G i))))
    (f : ∀ i q, A i q) (io : ∀ i, Q i → Bits × Bits)
    (h : Batch.Cells Γ (fun i j => ((call i j).requests (f i)).map (io i))
      (fun i j => Solvable.reply (R i).action ((call i j).run (f i)))) :
    Plays Γ (fun i => ((Tables.Collect.fill none (call i) (List.finRange (n i))).requests
      (f i)).map (io i)) (fun i => ((Payload.cosetCodec (m i)).option.vector (n i)).put
        (fun j => ((Tables.Collect.fill none (call i) (List.finRange (n i))).run (f i) j).map
          (GeneratorCoset.project (R i).action))) := by
  apply (Plays.vector hn h).congr
  · intro i
    rw [Tables.Collect.requests,List.map_flatMap]
  intro i
  simp only [Tables.Collect.at_index _ _ _ _ (List.mem_finRange _)]
  exact Batch.packed_codec (Payload.cosetCodec (m i)).option
    (fun j => ((call i j).run (f i)).map (GeneratorCoset.project (R i).action))

end GI.Quartic.OrdinaryRAM.Regular.Layers

