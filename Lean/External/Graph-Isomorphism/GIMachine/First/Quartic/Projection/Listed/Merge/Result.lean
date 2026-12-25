module

public import GIMachine.First.Quartic.Projection.Listed.Merge.Compact
public import GIMachine.First.Quartic.LabelCells.Unframe
public import GIMachine.First.Listed.Merge.Word

@[expose] public section

/-!
# Merging the exact stream of alternatives

The raw merger reads a counted list, so the framing machine first
counts all occurrences and removes precisely one frame from each.
Failures remain in the list until the merger filters them. The proof
uses a finite generating list only to instantiate the raw merger law.
No ambient generators are supplied to its machine.
-/

namespace GI.RAM.QuarticProjection.Listed.Merge

open Formula GI.Faithful

theorem raw_eq (M : Model) (zs : List (Option M.Pair)) :
    First.Listed.Merge.raw (M.n + M.n)
        (Codec.nat.put zs.length ++ zs.flatMap M.answer) =
      M.answer (GeneratorCoset.merge zs) := by
  let hi := Wreath.square_injective M.u M.inj
  let : Finite (M.S × M.S) := Finite.of_injective M.action hi
  let := Fintype.ofFinite (M.S × M.S)
  let R : Numbered (M.n + M.n) (M.n + M.n) (M.S × M.S) := {
    action := M.action
    injective := hi
    gens := Finset.univ.toList
    generated := by
      apply top_unique
      intro x _
      apply Subgroup.subset_closure
      exact Finset.mem_toList.mpr (Finset.mem_univ x)
    classBound := GammaHat.of_injective M.action hi (GammaHat.perm (by simp)) }
  have h := First.Listed.Merge.raw_eq R zs
  rw [First.Listed.Merge.stream_eq] at h
  exact h

variable {α : Type} {Γ : Context α} (M : α → Model)

theorem raw (zs : ∀ a, List (Option (M a).Pair))
    (hn : Num Γ (fun a => (M a).n))
    (hz : Word Γ (fun a => (M a).results (zs a))) :
    Word Γ (fun a => (M a).answer (GeneratorCoset.merge (zs a))) :=
  (First.Listed.Merge.raw_word (hn.add hn)
    (First.Quartic.LabelCells.frames_join (w := fun a => (M a).answer) (l := zs) hz)).congr
      (fun a => raw_eq (M a) (zs a))

theorem merge (zs : ∀ a, List (Option (M a).Pair))
    (hn : Num Γ (fun a => (M a).n))
    (hz : Word Γ (fun a => (M a).results (zs a))) :
    Word Γ (fun a => (M a).answer ((M a).merge (zs a))) :=
  shorten M (fun a => GeneratorCoset.merge (zs a)) hn (raw M zs hn hz)

end GI.RAM.QuarticProjection.Listed.Merge
