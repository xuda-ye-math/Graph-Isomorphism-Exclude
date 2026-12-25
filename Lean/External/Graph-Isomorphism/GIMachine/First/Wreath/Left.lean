module

public import GIMachine.First.Wreath.Exchange

@[expose] public section

/-!
# The independent coset

Only present cross cells contribute an exchange row. The count and
the row loop use exactly the same presence bit, in source order.
-/

namespace GI.RAM.First.Blocks

open GI.Tables GI.Faithful Formula

def cross (v : View) (i j : ℕ) := v.cell i (v.partner j)
def matched (v : View) (i : ℕ) := cross v i i

def present (w : Bits) : ℕ := if w.headD false then 1 else 0

def leftCount (v : View) :=
  ∑ i ∈ Finset.range v.arity, (length (matched v i) +
    ∑ j ∈ Finset.range v.arity, present (cross v i j))

def lifted (v : View) (i j : ℕ) :=
  if (cross v i j).headD false then
    exchangeRow v.degree v.arity i j (cross v i j) (matched v j)
  else []

def singles (v : View) (i : ℕ) :=
  (List.range (length (matched v i))).flatMap
    (fun k => localRow v.degree v.arity i (value v.degree (matched v i) k))

def leftRows (v : View) := (List.range v.arity).flatMap (fun i =>
  singles v i ++ (List.range v.arity).flatMap (lifted v i))

def leftRep (v : View) :=
  emit v.degree v.arity (inverse v.arity v.partner)
    (fun i => representative v.degree (matched v i))

def left (v : View) := (Codec.nat.put (leftCount v) ++ leftRows v) ++ leftRep v

theorem count_fin {α : Type} {n : ℕ} {f : ℕ → ℕ} {g : Fin n → List α}
    (h : ∀ i : Fin n, f i.val = (g i).length) :
    ∑ i ∈ Finset.range n, f i = ((List.finRange n).flatMap g).length := by
  have e := congrArg List.length (emit_fin (n := n) (f := fun i => ones (f i))
    (g := fun i => ones (g i).length) (fun i => congrArg RAM.ones (h i)))
  rw [sum_ones,ones_length,List.length_flatMap] at e
  simpa only [List.length_flatMap,ones_length] using e

variable {G : Type} [Group G] {s d : ℕ} {t : Grid G} {R : Numbered d s G}
    {z : t.Assignment} {v : Data s t.rows}

structure Represents (R : Numbered d s G) (z : t.Assignment) (v : Data s t.rows) : Prop where
  matching : v.matching = z.σ
  cells : ∀ i j, v.cells i j = (t.cell i j).map (GeneratorCoset.project R.action)

namespace Represents

variable (h : Represents R z v)
include h

theorem cross_eq (i j : Fin t.rows) :
    cross v.view i.val j.val =
      Meet.tag ((t.cell i (z.σ j)).map (GeneratorCoset.project R.action)) := by
  rw [cross,v.partner,h.matching,v.cell,h.cells]

theorem matched_eq (i : Fin t.rows) :
    matched v.view i.val = tagged R (z.matched i) := by
  rw [matched,h.cross_eq,z.matched_eq]
  rfl

theorem leftCount_eq : leftCount v.view = z.generators.length := by
  rw [leftCount,Grid.Assignment.generators]
  apply count_fin (n := t.rows)
  intro i
  rw [List.length_append,List.length_map,h.matched_eq,tagged,length_eq]
  apply congrArg (Nat.add _)
  apply count_fin (n := t.rows)
  intro j
  rw [h.cross_eq,Grid.Assignment.lifts]
  cases t.cell i (z.σ j) <;> rfl

theorem singles_eq (i : Fin t.rows) :
    singles v.view i.val = ((z.matched i).generators.map (Wreath.singleMap G _ i)).flatMap
      (row R t.rows) := by
  rw [singles,h.matched_eq,tagged,length_eq,List.flatMap_map]
  apply Meet.produce_list
  intro k
  exact localRow_eq R i _ _ (value_eq R _ k)

theorem lifted_eq (i j : Fin t.rows) :
    lifted v.view i.val j.val = (z.lifts i j).flatMap (row R t.rows) := by
  rw [lifted,h.cross_eq,h.matched_eq,Grid.Assignment.lifts]
  cases t.cell i (z.σ j) with
  | none => rfl
  | some a =>
    rw [ite_eq_left (by rfl),List.flatMap_map,Option.toList_some,List.flatMap_singleton]
    exact exchangeRow_eq R i j a (z.matched j)

theorem leftRows_eq : leftRows v.view = z.generators.flatMap (row R t.rows) := by
  rw [leftRows,Grid.Assignment.generators,List.flatMap_assoc]
  apply emit_fin (n := t.rows)
  intro i
  rw [List.flatMap_append,List.flatMap_assoc,h.singles_eq]
  exact congrArg (List.append _) (emit_fin (h.lifted_eq i))

theorem leftRep_eq : leftRep v.view = row R t.rows z.coset.rep := by
  apply emit_eq (s := s) (q := t.rows)
  · intro i
    exact inverse_eq z.σ v.view.partner (fun j => by rw [v.partner,h.matching]) i
  · intro i x
    rw [h.matched_eq]
    exact representative_eq R (z.matched i) x

theorem left_eq :
    left v.view = (Payload.cosetCodec _).put (z.coset.project (number R t.rows)) := by
  rw [left,h.leftCount_eq,h.leftRows_eq,h.leftRep_eq,coset_put]
  rfl

end Represents

end GI.RAM.First.Blocks
