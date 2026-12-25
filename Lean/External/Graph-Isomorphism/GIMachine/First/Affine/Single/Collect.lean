module

public import GIMachine.First.Affine.Single.Offsets

@[expose] public section

/-!
# Reading a field of the combined marking

The rows of a joined action are a concatenation. Each piece contributes
its local values shifted by the total width of its predecessors. The
final singleton accounts for the empty list of columns as well.
-/

namespace GI.RAM.First.Affine.Single

open Formula GI.Tables.Label GI.Tables.Label.Marking.Join

variable {G : Type} [Group G]

def combine (l : List (Marking G)) := l.foldr Marking.join (Marking.singleton G)

theorem points (l : List (Marking G)) :
    (combine l).n = (l.map Marking.n).sum + 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change x.n + (combine l).n = _
    rw [ih,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem parents (l : List (Marking G)) :
    (combine l).m = (l.map Marking.m).sum + 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change x.m + (combine l).m = _
    rw [ih,List.map_cons,List.sum_cons,Nat.add_assoc]

variable (d : Marking G → ℕ) (f : (M : Marking G) → Fin M.n → ℕ)

structure Field (d : Marking G → ℕ) (f : (M : Marking G) → Fin M.n → ℕ) : Prop where
  left : ∀ M N j, f (M.join N) (Marking.Join.left N.n j) = f M j
  right : ∀ M N j, f (M.join N) (Marking.Join.right M.n j) = d M + f N j
  last : ∀ i, f (Marking.singleton G) i = 0

def piece (M : Marking G) (shift : ℕ) :=
  fields (List.ofFn fun i => shift + f M i)

theorem piece_join (h : Field d f) (M N : Marking G) (b : ℕ) :
    piece f (M.join N) b = piece f M b ++ piece f N (b + d M) := by
  change (List.ofFn fun i : Fin (M.n+N.n) => b + f (M.join N) i).flatMap Codec.nat.put =
    (List.ofFn fun i => b + f M i).flatMap Codec.nat.put ++
      (List.ofFn fun i => b + d M + f N i).flatMap Codec.nat.put
  rw [List.ofFn_add,List.flatMap_append]
  have hl (i : Fin M.n) :
      f (M.join N) (i.castLE (Nat.le_add_right M.n N.n)) = f M i := h.left _ _ _
  have hr (i : Fin N.n) : f (M.join N) (i.natAdd M.n) = d M + f N i := h.right _ _ _
  simp only [hr,Nat.add_assoc]
  exact congrArg (fun v : Fin M.n → ℕ => (List.ofFn v).flatMap Codec.nat.put ++
    (List.ofFn fun i => b + (d M + f N i)).flatMap Codec.nat.put)
      (funext fun i => congrArg (b + ·) (hl i))

theorem collect (h : Field d f) (l : List (Marking G)) (b : ℕ) :
    piece f (combine l) b =
      (List.ofFn fun j : Fin l.length => piece f (l.get j) (b + offset d l j)).flatten ++
      Codec.nat.put (b + (l.map d).sum) := by
  induction l generalizing b with
  | nil =>
    change piece f (Marking.singleton G) b = Codec.nat.put (b+0)
    unfold piece fields
    change (List.ofFn fun i : Fin 1 => b + f (Marking.singleton G) i).flatMap _ = _
    simp [List.ofFn_succ]
    exact congrArg (fun t => Codec.nat.put (b+t)) (h.last (0 : Fin 1))
  | cons M l ih =>
    change piece f (M.join (combine l)) b = _
    rw [piece_join d f h,ih]
    erw [List.ofFn_succ]
    simp only [List.flatten_cons,List.get_cons_zero,offset_zero,Nat.add_zero,
      offset_succ,List.map_cons,List.sum_cons,Nat.add_assoc,List.append_assoc]
    rfl

theorem read_piece (M : Marking G) (i : Fin M.n) :
    field (piece f M 0) i.val = f M i := by
  rw [piece,field_fields _ _ (by simp),List.getElem_ofFn,Nat.zero_add]

end GI.RAM.First.Affine.Single
