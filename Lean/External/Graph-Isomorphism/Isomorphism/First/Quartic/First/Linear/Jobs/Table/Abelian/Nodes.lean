module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Prepare
public import GIMachine.First.Affine.Upper.Split

@[expose] public section

/-!
# Random access to the ordered subgroup lists

Both halves of the affine description use counted lists of
permutation lists. Iterating the existing skip operation retains
the exact generator order, including empty lists and repeated nodes.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

namespace Nodes

open GI.RAM.First.Affine.Upper

universe v

def code {s : ℕ} {A : Type v} (l : List A) (f : A → List (Perm s)) :=
  (Codec.permutation s).list.list.put (l.map f)

theorem code_eq {s : ℕ} {A : Type v} (l : List A) (f : A → List (Perm s)) :
    code l f = Codec.nat.put l.length ++ l.flatMap (fun a => (Codec.permutation s).list.put (f a)) := by
  change Codec.nat.put (l.map f).length ++ (l.map f).flatMap _ = _
  rw [List.length_map,List.flatMap_map]

variable {α : Type} {Γ : Context α} {A : α → Type v} {s : α → ℕ}
    (l : ∀ i, List (A i)) (f : ∀ i, A i → List (Perm (s i)))
    (h : Word Γ (fun i => code (l i) (f i)))

include h

theorem count : Num Γ (fun i => (l i).length) :=
  h.headField.congr (fun i => by rw [code_eq,field_zero])

theorem atIndex (hs : Num Γ s) (j : ∀ i, Fin (l i).length)
    (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => f i ((l i).get (j i))) := by
  have w := many_word hs (h.afterFields (Num.const _ 1)) hj
  apply Word.congr (Restrict.before_word w (skip_word hs w))
  intro i
  let c := (Codec.permutation (s i)).list.put
  let n := (j i).val
  let xs := (l i).take n
  let ys := (l i).drop (n+1)
  have e : l i = xs ++ (l i).get (j i) :: ys := by
    unfold xs ys n
    rw [List.get_eq_getElem,← List.drop_eq_getElem_cons (j i).isLt,List.take_append_drop]
  have near : (skip (s i))^[n] ((l i).flatMap (fun a => c (f i a))) =
      c (f i ((l i).get (j i))) ++ ys.flatMap (fun a => c (f i a)) := by
    conv => lhs; arg 3; rw [e,List.flatMap_append,List.flatMap_cons]
    have q := (skips (s i)).many (xs.map (f i))
      (c (f i ((l i).get (j i))) ++ ys.flatMap (fun a => c (f i a)))
    rw [List.length_map,List.flatMap_map,show xs.length = n from
      List.length_take_of_le (j i).isLt.le] at q
    exact q
  rw [code_eq,Restrict.after_one]
  change Restrict.before ((skip (s i))^[n] ((l i).flatMap (fun a => c (f i a))))
    (skip _ ((skip (s i))^[n] ((l i).flatMap (fun a => c (f i a))))) = _
  rw [near,skips,Restrict.before_append]

end Nodes

end GI.Quartic.TableRAM.Primitive.Abelian

