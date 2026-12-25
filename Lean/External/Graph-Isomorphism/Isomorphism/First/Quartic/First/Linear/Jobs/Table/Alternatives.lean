module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Conjunction
public import GIMachine.First.Listed.Merge.Word

@[expose] public section

/-!
# Evaluating a list of independent alternatives on a common base

The vector of branch answers uses the stream codec of the merger.
The output generators are therefore those obtained from the first
successful coset and the original list, in that order.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Session

variable (x : Session) {I : Type} (call : I → x.Plan) (l : List I)

abbrev alternatives := Listed.alternatives call l
abbrev values := (Listed.array call l).run x.f
abbrev stream := First.Listed.Merge.stream x.R (List.ofFn (x.values call l))

theorem alternatives_used (j : Fin l.length) (w : x.Request) (hw : x.used (call (l.get j)) w) :
    x.used (x.alternatives call l) w := by
  rw [used,alternatives,Listed.alternatives,Query.requests,Query.requests_bind,
    Query.requests,List.append_nil,Listed.array,Collect.requests]
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,hw⟩

theorem alternatives_visible :
    (List.finRange l.length).flatMap (fun j => x.visible (call (l.get j))) =
      x.visible (x.alternatives call l) := by
  rw [visible,alternatives,Listed.alternatives,Query.requests,Query.requests_bind,
    Query.requests,List.append_nil,Listed.array,Collect.requests,List.flatMap_assoc]

theorem stream_eq :
    Codec.nat.put l.length ++ (List.finRange l.length).flatMap
      (fun j => x.result (call (l.get j))) = x.stream call l := by
  rw [stream,First.Listed.Merge.stream_eq,List.length_ofFn,List.ofFn_eq_map,List.flatMap_map]
  simp only [values,Listed.array_at]
  rfl

theorem merged_eq : x.result (x.alternatives call l) =
    x.reply (shrink x.R (GeneratorCoset.merge (List.ofFn (x.values call l)))) := by
  rw [result,alternatives,Listed.alternatives,Query.run,Query.run_bind]
  rfl

end Session

variable {α : Type} {Γ : Context α} {x : α → Session} {I : α → Type}
    (call : ∀ i, I i → (x i).Plan) (l : ∀ i, List (I i))

theorem merged (hs : Num Γ (fun i => (x i).s))
    (hw : Word Γ (fun i => (x i).stream (call i) (l i))) :
    Word Γ (fun i => (x i).result ((x i).alternatives (call i) (l i))) := by
  let z := fun i => List.ofFn ((x i).values (call i) (l i))
  have out := shrinkWord (fun i => (x i).R) (fun i => GeneratorCoset.merge (z i)) hs
    ((First.Listed.Merge.raw_word hs hw).congr
      (fun i => First.Listed.Merge.raw_eq (x i).R (z i)))
  exact out.congr (fun i => ((x i).merged_eq (call i) (l i)).symm)

theorem alternatives (live : Ready Γ x
      (fun i => (x i).alternatives (call i) (l i)))
    (hn : Num Γ (fun i => (l i).length))
    (run : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (l (e i)).length, Num Δ (fun i => (j i).val) →
      let p := fun i => call (e i) ((l (e i)).get (j i))
      Ready Δ (fun i => x (e i)) p → Executes Δ (fun i => x (e i)) p) :
    Executes Γ x (fun i => (x i).alternatives (call i) (l i)) := by
  let p := fun i j => call i ((l i).get j)
  have cells : Batch.Cells Γ (fun i j => (x i).visible (p i j))
      (fun i j => (x i).result (p i j)) := by
    intro β Δ e addr he j hj
    let inc : Inclusion Γ Δ e := ⟨addr,he⟩
    apply run inc j hj
    exact (live.weaken inc).restrict _ (fun i =>
      (x (e i)).alternatives_used (call (e i)) (l (e i)) (j i))
  have all := Plays.congr (Plays.vector hn cells)
    (r := fun i => (x i).visible ((x i).alternatives (call i) (l i)))
    (v := fun i => (x i).stream (call i) (l i))
    (fun i => (x i).alternatives_visible (call i) (l i))
    (fun i => (x i).stream_eq (call i) (l i))
  apply Plays.finish all
  intro β e stream
  exact merged (x := fun i => x (e i)) (fun i => call (e i)) (fun i => l (e i))
    (live.degree.reindex e) stream

end GI.Quartic.TableRAM

