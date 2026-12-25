module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Cursor

@[expose] public section

/-!
# Iteration of a script with a bounded accumulator

The program runs the updates in order using the tape prefix actually
supplied. At the first missing response the cursor stops. One final
update then displays that request. This avoids a separate bound on
the size of a question while replaying an arbitrary prefix.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common GI.RAM.First.Image
open GI.Quartic.OrdinaryRAM.Regular.Layers.Batch

variable {α : Type} {Γ : Formula.Context α} {N B : α → ℕ}
    {p : ∀ i, Fin (N i) → Script} {u : α → ℕ → Bits}
    {b : α → Bool} {v w : α → Bits}

namespace Fold

theorem tick (x : ∀ i, Cursor (p i) (b i) (v i))
    (hn : Num Γ N) (turn : Turn Γ N p u) (old : Word Γ (fun i => record (u i) (x i))) :
    Word Γ (fun i => record (u i) (x i).next) := by
  obtain ⟨index,value,tape⟩ := read x old
  apply cases_word (isLess index hn)
  · let f := @Subtype.val α (fun i => (x i).pos < N i)
    let j := fun i : {i // (x i).pos < N i} => (⟨(x (f i)).pos,i.property⟩ : Fin (N (f i)))
    let port := fun i : {i // (x i).pos < N i} => (x (f i)).port i.property
    have step := turn (Δ := Γ.reindex f) (e := f) ⟨id,fun _ _ => rfl⟩ j
      (index.reindex f) (value.reindex f)
    have out := step id (fun i => (port i).visit) (tape.reindex f)
    have one := Num.const (Γ.reindex f) 1
    exact (out.iteTop (old.reindex f)
        (((index.reindex f).add one).put.append (out.drop one))).congr
      (fun i => advance (u (f i)) (x (f i)) i.property)
  · let f := @Subtype.val α (fun i => ¬(x i).pos < N i)
    apply (old.reindex f).congr
    intro i
    rw [(x (f i)).stopped i.property]
    rfl

variable (issued : ∀ i, Served ((List.finRange (N i)).flatMap (p i)) (w i) (b i) (v i))

theorem run (start : Word Γ (fun i => u i 0)) (hn : Num Γ N) (turn : Turn Γ N p u)
    (hb : Num Γ B) (small : ∀ i j, j ≤ N i → (u i j).length ≤ B i)
    (tape : Word Γ w) :
    Word Γ (fun i => record (u i) (sweep (issued i) (N i))) := by
  let y := fun i k => record (u i) (sweep (issued i) k)
  have first : Word Γ (fun i => y i 0) :=
    (Word.const Γ (Codec.nat.put 0)).append ((Fields.frame_word start).append tape)
  let Δ := (Γ.bindFin N).adjoin (fun z => y z.1 z.2.val)
  have prior : Word Δ (fun z => y z.1 z.2.val) := Word.input Δ none
  have inc : Inclusion Γ Δ Sigma.fst := ⟨fun j => some (some j),fun _ _ => rfl⟩
  have update : Word Δ (fun z => y z.1 (z.2.val+1)) :=
    tick (Γ := Δ) (N := fun z => N z.1) (p := fun z => p z.1)
      (b := fun z => b z.1) (v := fun z => v z.1) (u := fun z => u z.1)
      (fun z => sweep (issued z.1) z.2.val) (hn.weaken inc) (Turn.pull turn inc) prior
  have limit := (hn.add (Num.const _ 1)).add
    ((((Num.const _ 2).mul hb).add (Num.const _ 1)).add tape.length)
  exact Word.iterateFin (v := y) first hn update limit
    (fun i j _ => bound _ _ (Batch.bound (issued i) j) (small i))

theorem finish (hn : Num Γ N) (turn : Turn Γ N p u)
    (last : Word Γ (fun i => record (u i) (sweep (issued i) (N i)))) :
    Word Γ (fun i => report (u i (N i)) (b i) (v i)) := by
  let x := fun i => sweep (issued i) (N i)
  obtain ⟨index,value,tape⟩ := read x last
  apply cases_word (isLess index hn)
  · let f := @Subtype.val α (fun i => (x i).pos < N i)
    let j := fun i : {i // (x i).pos < N i} => (⟨(x (f i)).pos,i.property⟩ : Fin (N (f i)))
    have step := turn (Δ := Γ.reindex f) (e := f) ⟨id,fun _ _ => rfl⟩ j
      (index.reindex f) (value.reindex f)
    have out := step id (fun i => (missing (issued (f i)) i.property).2) (tape.reindex f)
    apply out.congr
    intro i
    change _ = report _ (b (f i)) _
    rw [(missing (issued (f i)) i.property).1]
    rfl
  · let f := @Subtype.val α (fun i => ¬(x i).pos < N i)
    have suffix := last.drop (index.add (Num.const _ 1))
    exact (((Word.bit Γ false).append suffix).reindex f).congr
      (fun i => exhausted (u (f i)) (x (f i)) i.property)

end Fold

theorem Plays.fold (start : Word Γ (fun i => u i 0)) (hn : Num Γ N)
    (turn : Fold.Turn Γ N p u) (hb : Num Γ B)
    (small : ∀ i j, j ≤ N i → (u i j).length ≤ B i) :
    Plays Γ (fun i => (List.finRange (N i)).flatMap (p i)) (fun i => u i (N i)) := by
  intro β f w v b issued tape
  have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
  have update : Fold.Turn (Γ.reindex f) (fun i => N (f i)) (fun i => p (f i))
      (fun i => u (f i)) := Fold.Turn.pull turn inc
  have done := Fold.run (Γ := Γ.reindex f) (N := fun i => N (f i)) (p := fun i => p (f i))
    (u := fun i => u (f i)) issued (start.reindex f) (hn.reindex f) update (hb.reindex f)
    (fun i => small (f i)) tape
  exact Fold.finish (Γ := Γ.reindex f) (N := fun i => N (f i)) (p := fun i => p (f i))
    (u := fun i => u (f i)) issued (hn.reindex f) update done

end GI.Quartic.OrdinaryRAM.Regular.Layers
