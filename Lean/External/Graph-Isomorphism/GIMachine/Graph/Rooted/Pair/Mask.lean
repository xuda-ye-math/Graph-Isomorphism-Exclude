module

public import GIMachine.Graph.Rooted.Pair.Data
public import GIMachine.Graph.Rooted.Formula.Vector

@[expose] public section

/-!
# Serializing one layer of the rooted trial

The mask contains one unary field per original label on each side.
Reading back an updated mask gives exactly the next picture, including
the values outside its valid domain. This keeps the enumeration used
for the next list of generators unchanged.
-/

namespace GI.Graph.Rooted.Pair

open GI.RAM.Formula GI.RAM.GraphControl.Rooted

def mask (n : ℕ) (f : ℕ → ℕ) := (List.range n).flatMap fun i => Codec.nat.put (f i)

def start (n a b : ℕ) := mask (n+n) (base n a b)

def advance (p : Picture) := mask p.order p.next.old

private theorem mask_length (n : ℕ) (f : ℕ → ℕ) (h : ∀ i, f i ≤ 1) :
    (mask n f).length ≤ 2*n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [mask, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append, Codec.nat_length, Nat.mul_succ]
    exact Nat.add_le_add ih (Nat.add_le_add_right (h k) _)

theorem start_length (n a b : ℕ) : (start n a b).length ≤ 4*n := by
  rw [show 4*n = 2*(n+n) by omega]
  exact mask_length _ _ (fun _ => by unfold base; split_ifs <;> decide)

theorem advance_length_le (p : Picture) : (advance p).length ≤ 2*p.order :=
  mask_length _ _ (fun _ => by simp only [Picture.next]; split_ifs <;> decide)

theorem advance_length (n : ℕ) (g h m : Bits) :
    (advance (picture n g h m)).length ≤ 4*n := by
  rw [show 4*n = 2*(n+n) by omega]
  exact advance_length_le _

theorem advance_eq (n : ℕ) (g h m : Bits) :
    picture n g h (advance (picture n g h m)) = (picture n g h m).next := by
  let p := picture n g h m
  have e : (fun i => if i < n+n then field (advance p) i else 0) = p.next.old := by
    funext i
    split
    · rename_i hi
      exact field_range _ _ _ hi
    · rename_i hi
      exact (next_outside n g h m i (not_lt.mp hi)).symm
  exact congrArg (fun f => Picture.mk (n+n) f p.adj) e

variable {n : ℕ} (G H : SimpleGraph (Fin n)) (a b : Fin n)

theorem start_old : (view G H (start n a.val b.val)).old = base n a.val b.val := by
  funext i
  change (if i < n+n then field (start n a.val b.val) i else 0) = _
  split
  · rename_i hi
    exact field_range _ _ _ hi
  · unfold base
    split_ifs <;> omega

theorem start_rep : (view G H (start n a.val b.val)).Represents
    (U G H a b) (R G H a b) 0 (label G H a b) := by
  refine ⟨label_injective G H a b, label_lt G H a b, ?_, view_edge G H a b _⟩
  intro i _
  rw [start_old]
  exact base_iff G H a b i

theorem advance_view (m : Bits) :
    view G H (advance (view G H m)) = (view G H m).next := advance_eq _ _ _ _

variable {G H a b} {m : Bits} {k : ℕ}

theorem advance_rep (h : (view G H m).Represents (U G H a b) (R G H a b) k (label G H a b)) :
    (view G H (advance (view G H m))).Represents (U G H a b) (R G H a b) (k+1)
      (label G H a b) := by
  rw [advance_view]
  exact h.step

end GI.Graph.Rooted.Pair
