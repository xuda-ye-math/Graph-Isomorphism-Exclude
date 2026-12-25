module

public import GIMachine.First.Quartic.Projection.Cyclic.Spread
public import GIReduce.Bound.Intersection.Encoding

@[expose] public section

/-!
# Merging branches with a common stabilizer

Every successful branch has the same Schreier generators. The merge
lists each translated representative immediately before its copy of
these generators. The empty success list has a separate failure tag.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Cyclic

open GI.Faithful Formula First First.Image First.Atom

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {S : α → Type} [∀ a, Group (S a)]
    (u : ∀ a, S a →* Perm (n a)) (l : ∀ a, List (GeneratorCoset (S a)))

def firstRep {G : Type} [Group G] (xs : List (GeneratorCoset G)) :=
  (xs.head?.map GeneratorCoset.rep).getD 1

theorem first_rep (hn : Num Γ n)
    (hl : PermList Γ (fun a => (l a).map (fun z => u a z.rep))) :
    Scan.Table Γ (fun a => u a (firstRep (l a))) := by
  have first := Probe.first hl hn
  apply (Word.iteEq hl.count (Num.const Γ 0) (Scan.Table.identity hn) first.data).congr
  intro a
  change (if ((l a).map (fun z => u a z.rep)).length = 0 then
      (Codec.permutation (n a)).put 1 else
      ((l a).map (fun z => u a z.rep)).head?.toList.flatMap (Codec.permutation (n a)).put)
    = (Codec.permutation (n a)).put (u a (firstRep (l a)))
  cases l a with
  | nil => simp only [firstRep,List.head?_nil,Option.map_none,Option.getD_none,map_one]; rfl
  | cons z xs =>
    rw [List.map_cons,List.length_cons,ite_eq_right (Nat.succ_ne_zero _)]
    change (Codec.permutation _).put (u a z.rep) ++ [] = (Codec.permutation _).put (u a z.rep)
    rw [List.append_nil]

theorem translated (s : ∀ a, List (S a)) (hs : ∀ a z, z ∈ l a → z.generators = s a)
    (hn : Num Γ n) (hl : PermList Γ (fun a => (l a).map (fun z => u a z.rep)))
    (ht : PermList Γ (fun a => (s a).map (u a)))
    (w : ∀ a, S a) (hw : Scan.Table Γ (fun a => u a (w a))) :
    PermList Γ (fun a => (GeneratorCoset.mergeList (l a) (w a)).map (u a)) := by
  let k := fun a => (l a).length
  let f := fun a (z : GeneratorCoset (S a)) => u a z.rep
  let row := fun a (z : GeneratorCoset (S a)) =>
    (u a z.rep * (u a (w a))⁻¹) :: z.generators.map (u a)
  have reps := Probe.entries (l := l) (f := f) hl hn
  have moves := reps.mul ((hw.inv hn).liftFin k) (hn.liftFin k)
  have rows : PermList (Γ.bindFin k) (fun z => row z.1 ((l z.1).get z.2)) := by
    apply Word.congr ((ht.liftFin k).cons moves)
    intro z
    dsimp only [row,f]
    rw [hs _ _ (List.get_mem _ _)]
  apply Word.congr (Probe.collect (l := l) row (Probe.count (l := l) (f := f) hl) rows)
  intro a
  simp only [GeneratorCoset.mergeList,List.map_flatMap,List.map_cons,map_mul,map_inv,row]

theorem merge_shared (s : ∀ a, List (S a)) (hs : ∀ a z, z ∈ l a → z.generators = s a)
    (hn : Num Γ n) (hl : PermList Γ (fun a => (l a).map (fun z => u a z.rep)))
    (ht : PermList Γ (fun a => (s a).map (u a))) :
    Word Γ (fun a => (Payload.cosetCodec (n a)).option.put
      ((GeneratorCoset.mergeSuccesses (l a)).map (GeneratorCoset.project (u a)))) := by
  have rep := first_rep u l hn hl
  have gens := translated u l s hs hn hl ht (fun a => firstRep (l a)) rep
  apply (Word.iteEq hl.count (Num.const Γ 0) (Word.bit Γ false)
    ((Word.bit Γ true).append (Word.append gens rep))).congr
  intro a
  dsimp only
  cases l a with
  | nil => rfl
  | cons z xs =>
    rw [List.map_cons,List.length_cons,ite_eq_right (Nat.succ_ne_zero _)]
    rfl

end GI.RAM.QuarticProjection.Cyclic
