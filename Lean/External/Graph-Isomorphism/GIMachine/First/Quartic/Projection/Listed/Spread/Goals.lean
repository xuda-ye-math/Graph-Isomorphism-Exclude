module

public import GIMachine.First.Quartic.Projection.Listed.Model
public import GIMachine.First.Quartic.Projection.Cyclic.Spread

@[expose] public section

/-!
# Emitting the child problems in traversal order

Every branch has the same stabilizer generators. The representatives
are stored as a separate counted list, then each is paired with those
generators in a length-delimited problem record.
-/

namespace GI.RAM.QuarticProjection.Listed.Spread

open Formula First First.Atom First.Image

variable {α : Type} {Γ : Context α}

theorem goals (M : α → Model) (l : ∀ a, List (M a).Pair)
    (s : ∀ a, List ((M a).S × (M a).S))
    (hs : ∀ a z, z ∈ l a → z.generators = s a) (hn : Num Γ (fun a => (M a).n))
    (hl : PermList Γ (fun a => (l a).map (fun z => (M a).action z.rep)))
    (ht : PermList Γ (fun a => (s a).map (M a).action)) :
    Word Γ (fun a => (M a).goals (l a)) := by
  let k := fun a => (l a).length
  let f := fun a (z : (M a).Pair) => (M a).action z.rep
  have count := Probe.count (l := l) (f := f) hl
  have reps := Probe.entries (l := l) (f := f) hl (hn.add hn)
  have encoded : Word (Γ.bindFin k) (fun z => (M z.1).coset ((l z.1).get z.2)) := by
    apply (Word.append (ht.liftFin k) reps).congr
    intro z
    unfold Model.coset
    unfold GeneratorCoset.project
    rw [hs _ _ (List.get_mem _ _)]
    rfl
  apply Restrict.flatMap_word (l := l) (f := fun a => Driver.frame ∘ (M a).coset) count
  exact (encoded.length.put.append encoded).congr fun _ => (Driver.frame_word _).symm

end GI.RAM.QuarticProjection.Listed.Spread
