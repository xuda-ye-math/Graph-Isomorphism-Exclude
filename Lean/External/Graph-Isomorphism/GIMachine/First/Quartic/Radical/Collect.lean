module

public import GIMachine.First.Affine.Single.Collect

@[expose] public section

/-!
# Joining a variable list of fully active layers

Each column contributes a consecutive interval of points. To combine the
parent tables, every entry is shifted by the number of preceding clusters.
For permutations the shift is the number of preceding points instead.
The terminal singleton occupies the last point and last cluster even
when the list is empty.
-/

namespace GI.RAM.First.Quartic.Collect

open Formula GI.Tables.Label GI.Tables.Label.Marking.Join GI.RAM.First.Affine.Single

variable {α : Type} {Γ : Context α} {G : α → Type} [∀ i, Group (G i)]
    (M : ∀ i, Marking (G i)) (f : ∀ i, (A : Marking (G i)) → Fin A.n → ℕ)

theorem shifted {u : α → ℕ} (hu : Num Γ u) (hn : Num Γ (fun i => (M i).n))
    (hf : Num (Γ.bindFin fun i => (M i).n) (fun j => f j.1 (M j.1) j.2)) :
    Word Γ (fun i => piece (f i) (M i) (u i)) := by
  have values := (hu.liftFin (fun i => (M i).n)).add hf
  apply (Word.tabulateFin hn (f := fun i j => Codec.nat.put (u i + f i (M i) j))
    values.put).congr
  intro i
  rw [piece,fields,List.flatMap_def,List.map_ofFn]
  rfl

variable (l : ∀ i, List (Marking (G i))) (d : ∀ i, Marking (G i) → ℕ)
  (hl : Num Γ (fun i => (l i).length))
  (hn : Num (Γ.bindFin fun i => (l i).length) (fun j => ((l j.1).get j.2).n))
  (hd : Num (Γ.bindFin fun i => (l i).length) (fun j => d j.1 ((l j.1).get j.2)))
  (hf : Num ((Γ.bindFin fun i => (l i).length).bindFin
      fun j => ((l j.1).get j.2).n)
    (fun k => f k.1.1 ((l k.1.1).get k.1.2) k.2))

include hl hn hd hf

theorem word (step : ∀ i, Affine.Single.Field (d i) (f i)) :
    Word Γ (fun i => piece (f i) (combine (l i)) 0) := by
  have h := offset_num d l hl hd
  have parts := shifted (fun j => (l j.1).get j.2) (fun j => f j.1)
    ((Num.const _ 0).add h) hn hf
  have blocks := Word.tabulateFin hl
    (f := fun i j => piece (f i) ((l i).get j) (0 + offset (d i) (l i) j)) parts
  have last := ((Num.const _ 0).add (total_num d l hl hd)).put
  exact (blocks.append last).congr (fun i => (collect (d i) (f i) (step i) (l i) 0).symm)

theorem entries (step : ∀ i, Affine.Single.Field (d i) (f i)) :
    Num (Γ.bindFin fun i => (combine (l i)).n) (fun j => f j.1 (combine (l j.1)) j.2) := by
  let n := fun i => (combine (l i)).n
  have h := word f l d hl hn hd hf step
  exact ((h.liftFin n).field (Num.finIndex Γ n)).congr
    (fun j => read_piece (f j.1) (combine (l j.1)) j.2)

end GI.RAM.First.Quartic.Collect
