module

public import GIMachine.First.Atom.Probe.Regular.Test
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Enumerating a small subgroup in the prescribed order

The diagonal columns compare equal exactly when the original elements
agree. Each round therefore performs the same expansion and pruning as
the right regular action. The subgroup size hypothesis bounds every
intermediate list, including the rounds after stabilization.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe.Regular

open Formula Image
open GI.Faithful (Perm)

def rows (v : View) (s : List v.G) (k : ℕ) :=
  columns ((Service.elements s k).map v.act)

theorem prune_eq (v : View) (s : List v.G) :
    Scan.prune (s.map (v.act.prod v.act)) =
      (Sift.prune (Service.right v.G) 1 s).map (v.act.prod v.act) := by
  induction s with
  | nil => rfl
  | cons g s ih =>
    rw [List.map_cons, Scan.prune, ih, List.filter_map, Sift.prune, List.map_cons]
    simp only [Function.comp_def, MonoidHom.prod_apply, ne_eq, v.faithful.eq_iff,
      Service.right, one_mul]

theorem next (v : View) (s : List v.G) (k : ℕ) :
    Scan.grow (columns (s.map v.act)) (rows v s k) = rows v s (k+1) := by
  have he (l : List v.G) : columns (l.map v.act) = l.map (v.act.prod v.act) := by
    rw [columns, List.map_map]
    rfl
  rw [rows, rows, he, he, he, Scan.grow, Service.elements, Service.elements,
    Sift.stages, ← prune_eq]
  simp only [Sift.expand, Sift.letters, List.map_append, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def, map_inv, map_mul]

theorem rows_bound (v : View) (s : List v.G) (cap k : ℕ)
    (hsize : Nat.card (listGroup s) ≤ cap) :
    ((Tables.Packet.columnCodec v.n v.n).list.put (rows v s k)).length ≤
      Scan.bound v.n v.n cap := by
  have : Finite v.G := Finite.of_injective _ v.faithful
  have h : (rows v s k).length ≤ cap := by
    rw [rows, columns, List.length_map, List.length_map]
    exact (Service.elements_bound s k).trans hsize
  apply (Scan.batch_bound _).trans
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ h)

variable {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G) (c : α → ℕ)

theorem rows_word (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hc : Num Γ c) (hsize : ∀ a, Nat.card (listGroup (s a)) ≤ c a) :
    Scan.Batch Γ (fun a => rows (v a) (s a) (c a)) := by
  let w := fun a k => (Tables.Packet.columnCodec (v a).n (v a).n).list.put (rows (v a) (s a) k)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  refine Word.iterate (v := w) ?_ hc ?_ (Scan.bound_num hn hn hc)
    (fun a k _ => rows_bound (v a) (s a) (c a) k (hsize a))
  · have init := (PermList.empty (fun a => (v a).n)).cons (Scan.Table.identity hn)
    apply Word.congr (columns_word init hn)
    intro a
    simp only [w, rows, Service.elements, Sift.stages, List.map_cons, List.map_nil, map_one]
  · have hn' : Num Δ (fun z => (v z.1).n) := hn.pull Prod.fst some (fun _ _ => rfl)
    have gens : Scan.Batch Δ (fun z => columns ((s z.1).map (v z.1).act)) :=
      Word.pull (columns_word hs hn) Prod.fst some (fun _ _ => rfl)
    have old : Scan.Batch Δ (fun z => rows (v z.1) (s z.1) z.2) := Word.input Δ none
    apply Word.congr ((old.expanded gens hn' hn').pruned hn' hn')
    intro z
    exact congrArg (Tables.Packet.columnCodec (v z.1).n (v z.1).n).list.put
      (next (v z.1) (s z.1) z.2)

theorem elements (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hc : Num Γ c) (hsize : ∀ a, Nat.card (listGroup (s a)) ≤ c a) :
    PermList Γ (fun a => (Service.elements (s a) (c a)).map (v a).act) := by
  have batch := rows_word v s c hn hs hc hsize
  apply Word.congr (Probe.mapTables (l := fun a => rows (v a) (s a) (c a))
    (fun _ => Prod.snd) batch.count (batch.entries hn hn).right)
  intro a
  simp only [rows, columns, List.map_map, Function.comp_def]

end GI.RAM.First.Atom.Probe.Regular
