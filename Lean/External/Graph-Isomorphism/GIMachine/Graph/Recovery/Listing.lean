module

public import GIMachine.Graph.Recovery.Read
public import GIMachine.Graph.Recovery.Query
public import GIMachine.Graph.Recovery.Invoke

@[expose] public section

/-!
# A pair of nested loops producing one complete generating list

The output has exactly n² slots. The counter loops visit the slots
backwards because each body prepends its result.
-/

namespace GI.RAM.Recovery
open Formula GI.Recovery GI.Recovery.Gadget

variable {α : Type} {Γ : Context α} {n B : α → ℕ} {p : Program}
    {G : ∀ a, SimpleGraph (Fin (n a))} {r : ∀ a, Rows (n a)}

def TrialsRun (p : Program) {k : ℕ} {A : SimpleGraph (Fin k)}
    (u : Rows k) (l : Square A) (t : ℕ) : Prop :=
  ∀ i y, RunsTo p (State.initial (query u i y))
    (cleanOutput ((Codec.answer _).put (l i y).val)) t

theorem slot {i y : ∀ a, Fin (n a)} (l : ∀ a, Square (G a)) (hn : Num Γ n)
    (hr : Word Γ (fun a => (Codec.rows _).put (r a)))
    (hi : Num Γ (fun a => (i a).val)) (hy : Num Γ (fun a => (y a).val))
    (run : ∀ a, TrialsRun p (r a) (l a) (B a)) :
    Paid Γ B (fun a => (Codec.permutation _).put (entry (l a (i a) (y a)))) := by
  apply Paid.invoke (query_word hn hr hi hy) (fun a => run a (i a) (y a))
  exact entry_word (fun a => l a (i a) (y a))
    (hn.pull id some (fun _ _ => rfl)) (Word.input (Γ.adjoin (fun a => (Codec.answer _).put (l a (i a) (y a)).val)) none)

theorem listing_word (l : ∀ a, Square (G a)) (hn : Num Γ n)
    (hr : Word Γ (fun a => (Codec.rows _).put (r a)))
    (run : ∀ a, TrialsRun p (r a) (l a) (B a)) :
    Paid Γ B (fun a => (Codec.permutation _).list.put (listing (l a))) := by
  let body := fun a i y => (Codec.permutation _).put (entry (l a i y))
  let n' := fun z : Σ a, Fin (n a) => n z.1
  have inner : Paid (Γ.bindFin n) (fun z => B z.1)
      (fun z => (List.ofFn (body z.1 z.2)).flatten) := by
    apply Paid.tabulateFin (hn.liftFin n) (f := fun z y => body z.1 z.2 y)
    exact slot (Γ := (Γ.bindFin n).bindFin n') (n := fun z => n z.1.1)
      (G := fun z => G z.1.1) (i := fun z => z.1.2) (y := fun z => z.2)
      (fun z => l z.1.1) ((hn.liftFin n).liftFin n') ((hr.liftFin n).liftFin n')
      ((Num.finIndex Γ n).liftFin n') (Num.finIndex _ _) (fun z => run z.1.1)
  have outer := Paid.tabulateFin hn (f := fun a i => (List.ofFn (body a i)).flatten) inner
  apply ((paid B (hn.mul hn).put).append outer).congr
  intro a
  change _ = Codec.nat.put (listing (l a)).length ++
    (listing (l a)).flatMap (Codec.permutation _).put
  rw [listing_length,listing,List.flatMap_def,List.map_flatten,List.flatten_flatten,
    List.map_ofFn,List.map_ofFn]
  simp only [Function.comp_def,List.map_ofFn]
  rfl

end GI.RAM.Recovery
