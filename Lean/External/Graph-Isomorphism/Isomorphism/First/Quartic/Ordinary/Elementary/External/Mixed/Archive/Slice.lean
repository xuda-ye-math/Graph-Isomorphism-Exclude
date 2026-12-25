module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Records

@[expose] public section

/-!
# Reading a consecutive run of whole replies
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

open Formula Image Replay

universe u

variable {X : Type u} {α : Type} {Γ : Context α} {f : X → Bits}
    {xs : α → List X}

theorem encode (n : Num Γ (fun i => (xs i).length))
    (h : Word Γ (fun i => (xs i).flatMap (fun x => wrap (f x)))) : Records Γ f xs := by
  apply (n.put.append h).congr
  intro i
  rw [receipts,List.length_map,List.flatMap_map]

theorem drop_prefix (f : X → Bits) (l r : List X) :
    (rest^[l.length]) ((l ++ r).flatMap (fun x => wrap (f x))) =
      r.flatMap (fun x => wrap (f x)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,List.flatMap_cons,List.length_cons,Function.iterate_succ_apply,
      rest_wrap,ih]

theorem Records.get (h : Records Γ f xs)
    (j : ∀ i, Fin (xs i).length) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => f ((xs i).get (j i))) :=
  h.read hj _ (fun i => (xs i).drop ((j i).val+1))
    (fun _ => List.cons_get_drop_succ.symm)

theorem Records.slice (h : Records Γ f xs) (l p r : α → List X)
    (cut : ∀ i, xs i = l i ++ (p i ++ r i))
    (hl : Num Γ (fun i => (l i).length)) (hp : Num Γ (fun i => (p i).length)) :
    Records Γ f p := by
  have ht : Word Γ (fun i => (p i ++ r i).flatMap (fun x => wrap (f x))) :=
    (retreat h.data hl).congr fun i => by rw [cut,drop_prefix]
  have hr : Word Γ (fun i => (r i).flatMap (fun x => wrap (f x))) :=
    (retreat ht hp).congr fun _ => drop_prefix _ _ _
  refine encode hp ((ht.reverse.drop hr.length).reverse.congr ?_)
  intro i
  rw [List.flatMap_append,List.reverse_append]
  rw [← List.length_reverse (as := (r i).flatMap _),List.drop_left,List.reverse_reverse]
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

