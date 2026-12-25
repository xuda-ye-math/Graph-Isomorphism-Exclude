module

public import Isomorphism.First.Quartic.LabelCells.Prepare
public import GIMachine.First.Quartic.LabelCells.Unframe
public import GIMachine.First.Quartic.Terminal.Merge
public import GIReduce.Table.Label.Alternatives

@[expose] public section

/-!
# Aggregating an ordered list of alternatives

Each target contributes one optional coset. The merge depends on the
list order, so both the reply and the trace use occurrences in the
original list, including repeated targets and failed branches.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelCells

open GI.RAM GI.RAM.First.Labels GI.RAM.First.Quartic.LabelCells GI.Tables
open GI.RAM.First.Quartic.LabelStack (frames)

universe u

variable {ι : Type u} (D : ι → Domain) {I : ι → Type} (l : ∀ i, List (I i))
    (call : ∀ i, I i → (D i).B.Cmd (Answer (D i).H))

theorem alternatives_log (i : ι) :
    (Label.alternatives (D i).S (l i) (call i)).requests (D i).B.f =
      (l i).flatMap (fun j => (call i j).requests (D i).B.f) := by
  rw [Label.alternatives,Fixed.Scope.gather,Query.requests,Query.requests_bind,Query.requests,
    Collect.requests,List.append_nil]
  have e := List.ofFn_getElem_eq_map (l i) (fun j => (call i j).requests (D i).B.f)
  rw [List.ofFn_eq_map] at e
  rw [List.flatMap_def,List.flatMap_def]
  exact congrArg List.flatten e

theorem alternatives_output (i : ι) :
    (Label.alternatives (D i).S (l i) (call i)).run (D i).B.f =
      shrink (D i).S.base (GeneratorCoset.merge
        ((l i).map (fun j => (call i j).run (D i).B.f))) := by
  let q := fun j => call i ((l i).get j)
  have eq : (Collect.fill none q (List.finRange (l i).length)).run (D i).B.f =
      (fun j => (q j).run (D i).B.f) :=
    funext fun j => Collect.at_index _ _ _ _ (List.mem_finRange j)
  rw [Label.alternatives,Fixed.Scope.gather,Query.run,Query.run_bind,Query.run,eq]
  exact congrArg (fun zs => shrink (D i).S.base (GeneratorCoset.merge zs))
    (List.ofFn_getElem_eq_map (l i) (fun j => (call i j).run (D i).B.f))

theorem alternatives_reply :
    Transform (fun i => pair (D i).header
      (frames (fun j => (D i).wire ((call i j).run (D i).B.f)) (l i)))
      (fun i => (D i).wire ((Label.alternatives (D i).S (l i) (call i)).run (D i).B.f)) := by
  let zs := fun i => (l i).map (fun j => (call i j).run (D i).B.f)
  have g : Transform (fun i => First.Listed.results (D i).S.base (zs i))
      (fun i => First.Listed.merged (D i).S.base (zs i)) :=
    First.Quartic.Terminal.merge (G := fun i => (D i).H)
      (d := fun i => (D i).B.d) (p := fun i => (D i).B.p) (fun i => (D i).S.base) zs
  intro α Γ e h
  obtain ⟨hd,hf⟩ := readPair h
  have hn := (read_header (D := D ∘ e) hd).1
  have hx : Formula.Word Γ (fun a => First.Listed.results (D (e a)).S.base (zs (e a))) := by
    refine (hn.put.append (frames_join hf)).congr (fun a => ?_)
    dsimp only [zs,Function.comp_apply]
    rw [First.Listed.results_eq,List.length_map,List.flatMap_map]
    rfl
  refine (g e hx).congr (fun a => ?_)
  dsimp only
  rw [alternatives_output]
  rfl

theorem alternatives {x : ι → Bits}
    (h : Run (fun i => (D i).B) x
      (fun i => frames (fun j => (D i).wire ((call i j).run (D i).B.f)) (l i))
      (fun i => (l i).flatMap (fun j => (call i j).requests (D i).B.f))) :
    Run (fun i => (D i).B) (fun i => pair (D i).header (x i))
      (fun i => (D i).wire ((Label.alternatives (D i).S (l i) (call i)).run (D i).B.f))
      (fun i => (Label.alternatives (D i).S (l i) (call i)).requests (D i).B.f) :=
  ((h.withSuffix (fun i => (D i).header)).before (alternatives_reply D l call)).congr
    (fun _ => rfl) (fun _ => rfl) (fun i => (alternatives_log D l call i).symm)

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelCells
