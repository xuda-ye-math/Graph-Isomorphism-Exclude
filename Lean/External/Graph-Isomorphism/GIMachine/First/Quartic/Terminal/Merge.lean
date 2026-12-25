module

public import GIMachine.First.Listed.Merge.Result
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# A uniform merger for projected cells

The input consists of the permutation degree and a counted stream of
optional cosets. Compression takes place after merging in stream order.
-/

namespace GI.RAM.First.Quartic.Terminal

open GI.Tables GI.Faithful Formula Labels

universe u

variable {ι : Type u} {G : ι → Type} [∀ i, Group (G i)] {d p : ι → ℕ}
    (R : ∀ i, Numbered (d i) (p i) (G i)) (zs : ∀ i, List (Answer (G i)))

theorem merge : Transform (fun i => Listed.results (R i) (zs i))
    (fun i => Listed.merged (R i) (zs i)) := by
  intro α Γ e h
  have hd := readNat (n := fun a => p (e a))
    (x := fun a => Listed.Merge.stream (R (e a)) (zs (e a))) h
  let y := fun a : α => Listed.Merge.Job.ofInput (R (e a)) (zs (e a))
  have hw := Restrict.compact_word hd.1 (r := fun a => (y a).result)
    ((Listed.Merge.raw_word hd.1 hd.2).congr fun a => (y a).exact)
  exact hw.congr fun a => Listed.Merge.Job.answer_eq _ _

end GI.RAM.First.Quartic.Terminal
