module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Slice

@[expose] public section

/-!
# Combining complete runs of variable length
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

open Formula Image Replay

universe u

variable {X : Type u} {α : Type} {Γ : Context α} {f : X → Bits}
    {xs : α → List (List X)}

def chunk (xs : α → List (List X)) (i : Σ a, Fin (xs a).length) :=
  (xs i.1).get i.2

private theorem data_flatten (f : X → Bits) (l : List (List X)) :
    (l.map (fun q => q.flatMap f)).flatten = l.flatten.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.flatten_cons,List.flatten_cons,List.flatMap_append,ih]

theorem Records.flatten (n : Num Γ (fun i => (xs i).length))
    (h : Records (Γ.bindFin (fun i => (xs i).length)) f (chunk xs)) :
    Records Γ f (fun i => (xs i).flatten) := by
  apply encode
  · apply (Num.sumFin n (f := fun i j => ((xs i).get j).length) h.count).congr
    intro i
    change (∑ j : Fin (xs i).length, (xs i)[j.val].length) = _
    rw [← Fin.sum_ofFn,List.ofFn_getElem_eq_map,List.length_flatten]
  · let g := fun x => wrap (f x)
    apply (Word.tabulateFin n (f := fun i j => ((xs i).get j).flatMap g) h.data).congr
    intro i
    change (List.ofFn (fun j : Fin (xs i).length => (xs i)[j.val].flatMap g)).flatten = _
    rw [List.ofFn_getElem_eq_map]
    exact data_flatten g _

theorem tabulate {xs : α → List X}
    (n : Num Γ (fun i => (xs i).length))
    (h : Word (Γ.bindFin (fun i => (xs i).length)) (fun z => f ((xs z.1).get z.2))) :
    Records Γ f xs := by
  apply encode n
  apply (Word.tabulateFin n (f := fun i j => wrap (f ((xs i).get j))) (wrapping h)).congr
  intro i
  change (List.ofFn (fun j : Fin (xs i).length => wrap (f ((xs i)[j.val])))).flatten = _
  rw [List.ofFn_getElem_eq_map (xs i) (fun x => wrap (f x)),List.flatMap_def]
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

