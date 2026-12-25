module

public import GIReduce.Graph.Rooted.Packet
public import GIReduce.Graph.Rooted.Grid

@[expose] public section

/-!
# Testing numbered packets on the abstract carriers

The representation on each carrier is specified on forward images.
In particular, the inverse used in the definition of a right action
is canceled before sending a generator to the string service.
-/

namespace GI.Graph.Rooted

structure Table where
  count : ℕ
  image : ℕ → ℕ → ℕ

variable {A X Y : Type} {d : ℕ} {q : Request d}

/-- The rows are aligned with the given list, including repetitions. -/
structure Table.Tracks (t : Table) (xs : List A) (e : X ≃ Fin (Nat.card X))
    (σ : A → Equiv.Perm X) : Prop where
  length : t.count = xs.length
  move : ∀ (i : Fin xs.length) (x : X),
    t.image i.val (e x).val = (e (σ (xs.get i) x)).val

theorem Table.Tracks.map {t : Table} {xs : List A} {e : X ≃ Fin (Nat.card X)}
    {σ : Y → Equiv.Perm X} {f : A → Y} (h : t.Tracks xs e (fun a => σ (f a))) :
    t.Tracks (xs.map f) e σ := by
  refine ⟨h.length.trans (List.length_map _).symm, fun i x => ?_⟩
  rw [List.get_eq_getElem, List.getElem_map]
  exact h.move ⟨i.val,by simpa using i.isLt⟩ x

theorem Table.Tracks.append {t u : Table} {xs ys : List A} {e : X ≃ Fin (Nat.card X)}
    {σ : A → Equiv.Perm X} (h : t.Tracks xs e σ) (g : u.Tracks ys e σ) :
    (Table.mk (t.count + u.count)
      (fun i => if i < t.count then t.image i else u.image (i-t.count))).Tracks
        (xs ++ ys) e σ := by
  refine ⟨by simp only [h.length,g.length,List.length_append],fun i x => ?_⟩
  dsimp only
  rw [h.length,List.get_eq_getElem]
  split
  · rename_i hi
    rw [List.getElem_append_left hi]
    exact h.move ⟨i.val,hi⟩ x
  · rename_i hi
    rw [List.getElem_append_right (not_lt.mp hi)]
    have hi' : i.val < xs.length + ys.length := by simpa only [List.length_append] using i.isLt
    exact g.move ⟨i.val-xs.length,by omega⟩ x

theorem coordinates {a : Packet} (e : Numbering q)
    (hp : a.p = Nat.card q.P) (hx : a.x = Nat.card q.X)
    (hf : (Table.mk a.count a.first).Tracks q.generators.elems e.first q.faithful)
    (hs : ∀ (i : Fin q.generators.elems.length) (x : q.X),
      a.second i.val (e.second x).val =
        (e.second (q.action.toPerm (q.generators.elems.get i) x)).val)
    (hc : ∀ x : q.X, a.color (e.second x).val = q.string x) :
    a.Exact e.payload := by
  refine ⟨hp,hx,hf.length.trans (List.length_map _).symm,?_,?_,?_⟩
  · intro i j
    change Fin (q.generators.elems.map e.paired).length at i
    obtain ⟨x,rfl⟩ := e.first.surjective j
    have hi : i.val < q.generators.elems.length := by
      simpa only [List.length_map] using i.isLt
    let k : Fin q.generators.elems.length := ⟨i.val,hi⟩
    change a.first i.val (e.first x).val = (((q.generators.elems.map e.paired).get i).1 (e.first x)).val
    rw [List.get_eq_getElem,List.getElem_map]
    change a.first k.val (e.first x).val = (e.first
      (q.faithful (q.generators.elems.get k) (e.first.symm (e.first x)))).val
    rw [Equiv.symm_apply_apply]
    exact hf.move k x
  · intro i j
    change Fin (q.generators.elems.map e.paired).length at i
    obtain ⟨x,rfl⟩ := e.second.surjective j
    have hi : i.val < q.generators.elems.length := by
      simpa only [List.length_map] using i.isLt
    let k : Fin q.generators.elems.length := ⟨i.val,hi⟩
    change a.second i.val (e.second x).val = (((q.generators.elems.map e.paired).get i).2 (e.second x)).val
    rw [List.get_eq_getElem,List.getElem_map]
    change a.second k.val (e.second x).val = (e.second
      (q.action.toPerm (q.generators.elems.get k) (e.second.symm (e.second x)))).val
    rw [Equiv.symm_apply_apply]
    exact hs k x
  · intro j
    obtain ⟨x,rfl⟩ := e.second.surjective j
    change a.color (e.second x).val = q.string (e.second.symm (e.second x))
    rw [Equiv.symm_apply_apply]
    exact hc x

def pairImage (n : ℕ) (u : ℕ → ℕ) (i : ℕ) : ℕ :=
  cell n (u (row n i)) (u (col n i))

theorem pairImage_eq [Finite X] (e : X ≃ Fin (Nat.card X))
    (u : ℕ → ℕ) (σ : Equiv.Perm X)
    (h : ∀ x, u (e x).val = (e (σ x)).val) (x y : X) :
    pairImage (Nat.card X) u (square e (x,y)).val = (square e (σ x,σ y)).val := by
  rw [pairImage,square_val,row_cell (e x).isLt (e y).isLt,
    col_cell (e x).isLt (e y).isLt,h,h,square_val]

theorem pairForward [Group A] (π : A →* Equiv.Perm X) (g : A) (x y : X) :
    (orderedPairs π).toPerm g (x,y) = (π g x,π g y) := by
  simp [orderedPairs]

end GI.Graph.Rooted
