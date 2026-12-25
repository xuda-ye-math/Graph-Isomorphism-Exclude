module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Gather
public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Vector

@[expose] public section

/-!
# A framed batch over an arbitrary list

Indices at this layer refer to occurrences, so equal elements in the
list issue independent copies of their dialogues. The count used by
the vector primitive is recovered by scanning the input frames.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

namespace Frames

open GI.RAM.First.Quartic.LabelCells (frame_at frames_num)

theorem flat {I V : Type} (l : List I) (f : I → List V) :
    (List.finRange l.length).flatMap (fun j => f (l.get j)) = l.flatMap f := by
  have eq : (List.finRange l.length).map l.get = l := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  exact (List.flatMap_map (l := List.finRange l.length) (f := l.get) (g := f)).symm.trans
    (congrArg (List.flatMap f) eq)

variable {α : Type} {Γ : Context α} {I : α → Type} {jobs : ∀ i, List (I i)}
    {x y : ∀ i, I i → Bits} {l : ∀ i, I i → Script}

theorem member (h : Word Γ (fun i => frames (x i) (jobs i)))
    (j : ∀ i, Fin (jobs i).length) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => x i ((jobs i).get (j i))) := by
  choose tail eq using fun i => frame_at (x i) (jobs i) (j i)
  exact (readPair ((First.Quartic.Restriction.skip_many h hj).congr eq)).1

theorem plays (h : Word Γ (fun i => frames (x i) (jobs i)))
    (one : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ j : ∀ i, I (e i), (∀ i, j i ∈ jobs (e i)) →
        Word Δ (fun i => x (e i) (j i)) →
          Plays Δ (fun i => l (e i) (j i)) (fun i => y (e i) (j i))) :
    Plays Γ (fun i => (jobs i).flatMap (l i)) (fun i => frames (y i) (jobs i)) := by
  let a := fun i j => Driver.frame (y i ((jobs i).get j))
  let q := fun i j => l i ((jobs i).get j)
  have batch : Batch.Cells Γ q a := by
    intro β Δ e r eq j hj
    have hx := member (x := fun i => x (e i)) (jobs := fun i => jobs (e i))
      (h.pull e r eq) j hj
    have run := one e ⟨r,eq⟩ (fun i => (jobs (e i)).get (j i)) (fun _ => List.get_mem ..) hx
    exact run.finish (fun _ hw => First.Listed.Pack.frame_word hw)
  have run := Plays.vector (frames_num h) batch
  have joined : Plays Γ (fun i => (jobs i).flatMap (l i))
      (fun i => Codec.nat.put (jobs i).length ++ frames (y i) (jobs i)) := by
    apply run.congr (fun i => flat (jobs i) (l i))
    exact fun i => congrArg (fun t => Codec.nat.put (jobs i).length ++ t)
      (flat (jobs i) (fun j => Driver.frame (y i j)))
  exact joined.finish (fun _ hw => (readNat hw).2)

end Frames

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

