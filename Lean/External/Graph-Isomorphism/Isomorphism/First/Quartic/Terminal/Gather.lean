module

public import GIMachine.First.Quartic.Terminal.Merge
public import Isomorphism.First.Caller.Active.Run
public import GIReduce.Table.Fixed.Gather

@[expose] public section

/-!
# Last step of an active gather

The stream contains one field per trial, even if the trial failed.
The length and the degree are the only two extra fields in the input.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal

open GI.RAM GI.RAM.First.Labels GI.RAM.Formula GI.Tables

universe u

variable {ι : Type u} (D : ι → Domain) (zs : ∀ i, List (Answer (D i).H))

theorem merge :
    Run (fun i => (D i).B) (fun i => First.Listed.results (D i).S.base (zs i))
      (fun i => (D i).wire (shrink (D i).S.base (GeneratorCoset.merge (zs i)))) (fun _ => []) :=
  Run.basic (First.Quartic.Terminal.merge (G := fun i => (D i).H)
    (d := fun i => (D i).B.d) (p := fun i => (D i).B.p) (fun i => (D i).S.base) zs)

variable {m : ι → ℕ} (call : ∀ i, Fin (m i) → (D i).B.Cmd (Answer (D i).H))
    (x : ι → Bits)

def stream (i : ι) := Codec.nat.put (D i).B.p ++ (Codec.nat.put (m i) ++
  (List.finRange (m i)).flatMap (fun j => (D i).wire ((call i j).run (D i).B.f)))

theorem stream_eq (i : ι) :
    First.Listed.results (D i).S.base (List.ofFn fun j => (call i j).run (D i).B.f) =
      stream D call i := by
  change _ ++ First.Listed.Merge.stream _ _ = _
  rw [First.Listed.Merge.stream_eq,List.length_ofFn,List.ofFn_eq_map,List.flatMap_map]
  rfl

theorem gather
    (h : Run (fun i => (D i).B) x (stream D call)
      (fun i => (List.finRange (m i)).flatMap fun j => (call i j).requests (D i).B.f)) :
    Run (fun i => (D i).B) x
      (fun i => (D i).wire (((D i).S.gather (call i)).run (D i).B.f))
      (fun i => ((D i).S.gather (call i)).requests (D i).B.f) := by
  have g := merge D (fun i => List.ofFn (fun j => (call i j).run (D i).B.f))
  simp only [stream_eq D call] at g
  apply (h.seq g).congr (fun _ => rfl)
  · intro i
    rw [Fixed.Scope.gather, Query.run, Query.run_bind, Query.run]
    have eq : (Collect.fill none (call i) (List.finRange (m i))).run (D i).B.f =
        (fun j => (call i j).run (D i).B.f) :=
      funext fun j => Collect.at_index _ _ _ _ (List.mem_finRange j)
    rw [eq]
  · intro i
    rw [Fixed.Scope.gather, Query.requests, Query.requests_bind, Query.requests,
      Collect.requests, List.append_nil]

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal
