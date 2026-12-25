module

public import GIMachine.First.Restrict.Keep

@[expose] public section

/-!
# Counted lists of records

The source objects are mathematical parameters only. The formula reads
their count and the encodings in order, including repeated values.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Batch

open GI.RAM GI.RAM.Formula GI.RAM.First

def encode {X : Type} (xs : List X) (f : X → Bits) :=
  Codec.nat.put xs.length ++ xs.flatMap f

variable {α : Type} {Γ : Formula.Context α} {X Y : α → Type}
    {xs ys : ∀ i, List (X i)} {f : ∀ i, X i → Bits}

theorem length (h : Word Γ (fun i => encode (xs i) (f i))) :
    Num Γ (fun i => (xs i).length) :=
  h.headField.congr (fun _ => field_zero _ _)

theorem body (h : Word Γ (fun i => encode (xs i) (f i))) :
    Word Γ (fun i => (xs i).flatMap (f i)) :=
  (h.afterFields (Num.const _ 1)).congr fun _ => Restrict.after_one _ _

theorem append (hx : Word Γ (fun i => encode (xs i) (f i)))
    (hy : Word Γ (fun i => encode (ys i) (f i))) :
    Word Γ (fun i => encode (xs i ++ ys i) (f i)) := by
  apply (((length hx).add (length hy)).put.append ((body hx).append (body hy))).congr
  intro i
  rw [encode,List.length_append,List.flatMap_append]

theorem build (xs : ∀ i, List (X i)) (f : ∀ i, X i → Bits)
    (hn : Num Γ (fun i => (xs i).length))
    (he : Word (Γ.bindFin fun i => (xs i).length)
      (fun z => f z.1 ((xs z.1).get z.2))) :
    Word Γ (fun i => encode (xs i) (f i)) :=
  hn.put.append (Restrict.flatMap_word (l := xs) (f := f) hn he)

theorem collect (xs : ∀ i, List (X i)) (rows : ∀ i, X i → List (Y i))
    (emit : ∀ i, Y i → Bits)
    (hn : Num Γ (fun i => (xs i).length))
    (he : Word (Γ.bindFin fun i => (xs i).length)
      (fun z => encode (rows z.1 ((xs z.1).get z.2)) (emit z.1))) :
    Word Γ (fun i => encode ((xs i).flatMap (rows i)) (emit i)) := by
  have hs : Num Γ (fun i => ((xs i).flatMap (rows i)).length) := by
    apply (Num.sumFin hn (f := fun i j => (rows i ((xs i).get j)).length)
      (length he)).congr
    intro i
    rw [List.length_flatMap,← Fin.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map (xs i) (fun x => (rows i x).length))
  have hb := Restrict.flatMap_word (l := xs)
    (f := fun i x => (rows i x).flatMap (emit i)) hn (body he)
  apply (hs.put.append hb).congr
  intro i
  rw [encode,List.flatMap_assoc]

theorem mapped (xs : ∀ i, List (X i)) (g : ∀ i, X i → Y i) (emit : ∀ i, Y i → Bits)
    (hn : Num Γ (fun i => (xs i).length))
    (he : Word (Γ.bindFin fun i => (xs i).length)
      (fun z => emit z.1 (g z.1 ((xs z.1).get z.2)))) :
    Word Γ (fun i => encode ((xs i).map (g i)) (emit i)) := by
  apply (build xs (fun i x => emit i (g i x)) hn he).congr
  intro i
  rw [encode,encode,List.length_map,List.flatMap_map]

theorem codec (c : ∀ i, Codec (Y i)) (g : ∀ i, X i → Y i)
    (h : Word Γ (fun i => encode (xs i) (fun x => (c i).put (g i x)))) :
    Word Γ (fun i => (c i).list.put ((xs i).map (g i))) := by
  apply h.congr
  intro i
  change _ = Codec.nat.put ((xs i).map (g i)).length ++
      ((xs i).map (g i)).flatMap (c i).put
  rw [encode,List.length_map,List.flatMap_map]

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Batch

