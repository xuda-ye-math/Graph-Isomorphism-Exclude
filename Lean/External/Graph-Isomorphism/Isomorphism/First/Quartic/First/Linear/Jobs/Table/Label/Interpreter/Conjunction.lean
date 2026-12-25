module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Ready
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Intersect
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Reverse
public import GIMachine.First.Listed.Merge.Word

@[expose] public section

/-!
# A conjunction under the internal wreath port

The stream is indexed in reverse order. Every issued pair request
belongs to this same conjunction. Only the compressed accumulator
crosses an iteration boundary.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

open GI.RAM.First.Listed.Merge (stream stream_eq entry_word entry_eq)

variable {α : Type} {Γ : Context α} {x : α → Session}

theorem conjunction (hd : ∀ i, 1 ≤ (x i).d) (c : ∀ i, List (x i).Value)
    (live : SessionPort.Plain Γ x (fun i => (x i).used ((x i).conjunction (hd i) (c i))))
    (ambient : Word Γ (fun i => (x i).reply (Orbit.start (x i).R)))
    (data : Word Γ (fun i => stream (x i).R (c i))) :
    Executes Γ x (fun i => (x i).conjunction (hd i) (c i)) := by
  have packed : Word Γ (fun i => Codec.nat.put (c i).length ++
      (c i).flatMap (First.Listed.Merge.tag (x i).R)) :=
    data.congr (fun i => stream_eq _ _)
  have hn := (readNat packed).1
  let n := fun i => (c i).length
  let u := fun i k => (x i).result ((x i).suffix (hd i) (c i) k)
  let p := fun i j => (x i).visible ((x i).turn (hd i) (c i) j)
  have start : Word Γ (fun i => u i 0) := by
    apply ambient.congr
    intro i
    dsimp only [u]
    rw [(x i).suffix_zero]
    rfl
  have step : Fold.Turn Γ n p u := by
    intro β Δ e inc j hj state
    have current := (live.weaken inc).restrict
      (fun i => (x (e i)).used ((x (e i)).turn (hd (e i)) (c (e i)) (j i)))
      (fun i => (x (e i)).turn_used (hd (e i)) (c (e i)) (j i))
    let idx := fun i => (x (e i)).index (c (e i)) (j i)
    have value := (entry_word (live.size.weaken inc) (data.weaken inc)
      ((hn.weaken inc).sub (hj.add (Num.const _ 1)))).congr
        (fun i => entry_eq (x (e i)).R (c (e i)) (idx i))
    have run := SessionPort.meet (x := fun i => x (e i)) (fun i => hd (e i))
      (fun i => (x (e i)).operand (c (e i)) (j i))
      (fun i => ((x (e i)).suffix (hd (e i)) (c (e i)) (j i).val).run (x (e i)).f)
      value state current
    exact Plays.congr run (fun _ => rfl)
      (fun i => (x (e i)).suffix_value (hd (e i)) (c (e i)) (j i))
  have cap := Cap.fixed_power (live.size.add (Num.const _ 2)) 7
  have run := Plays.fold (p := p) (u := u) start hn step cap (by
    intro i j _
    let s := (c i).drop ((c i).length-j)
    exact Graph.FirstPlans.Frame.Layers.Primitive.display_length (x i).R _
      (Tables.Listed.conjunction_compact (x i).R (x i).r (x i).t (hd i) (x i).f s)
      (Nat.le_succ _) (Nat.le_add_left _ _))
  apply Plays.congr run
  · intro i
    dsimp only
    rw [Session.visible,(x i).conjunction_requests,List.flatMap_assoc]
  · intro i
    dsimp only [u]
    rw [(x i).suffix_full]

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

