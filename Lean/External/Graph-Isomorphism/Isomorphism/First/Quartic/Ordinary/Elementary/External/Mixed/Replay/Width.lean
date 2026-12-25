module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Replay.Tape
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Replay.Clock

@[expose] public section

/-!
# Linear storage in answer width times request count
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

open Formula Image

universe u

namespace Machine

variable {X : Type u} (M : Machine X) {r x : X} {c : ℕ}

def Fits (r : X) (c : ℕ) :=
  ∀ x, M.Visit r x → (M.input x).length ≤ c ∧ (M.answer x).length ≤ c

def weight (c : ℕ) := 4*c + 4

variable {M}

private theorem bound_data (xs : List X) (h : ∀ y ∈ xs, (M.answer y).length ≤ c) :
    ((xs.map M.answer).flatMap wrap).length ≤ (2*c+1)*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ho := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.flatMap_cons,List.length_append,wrap,Codec.nat_length,
      List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem Fits.entry_size (h : M.Fits r c) (hx : M.Visit r x)
    (xs ys : List X) (cut : M.children x = xs ++ ys) (p : Bits) :
    (entry (M.input x) (M.log xs) p).length ≤ weight c * (xs.length+1) + p.length := by
  have hi := (h x hx).1
  have hl := bound_data (M := M) (c := c) xs (fun y hy =>
    (h y (.child hx (by rw [cut]; exact List.mem_append_left _ hy))).2)
  simp only [entry,wrap,log,receipts,List.length_append,Codec.nat_length,
    List.length_map,weight,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.mul_one] at *
  omega

theorem Fits.stack (h : M.Fits r c) (t : M.Trail r x) :
    t.word.length + weight c * M.fee x ≤ weight c * M.fee r := by
  induction t with
  | root => simp [Trail.word]
  | @push x y seen todo cut prev ih =>
    have he := h.entry_size prev.visit seen (y::todo) cut prev.word
    have hs : seen.length + 1 + M.fee y ≤ M.fee x := by
      have hp := M.pays x
      rw [cut,List.length_append,List.length_cons,List.map_append,List.map_cons,
        List.sum_append,List.sum_cons] at hp
      omega
    have hk := Nat.mul_le_mul_left (weight c) hs
    rw [Nat.mul_add] at hk
    rw [Trail.word]
    omega

theorem Fits.width (h : M.Fits r c) (s : Option (M.Frame r)) :
    (encode s).length ≤ weight c * (M.fee r + 1) + 2 := by
  cases s with
  | none =>
    have ho := (h r .root).2
    rw [encode,List.length_append,Codec.nat_length,Nat.mul_add,Nat.mul_one,weight]
    omega
  | some f =>
    have ht := h.stack f.trail
    have he := h.entry_size f.trail.visit f.seen f.todo f.cut f.trail.word
    have hs : f.seen.length ≤ M.fee f.node := by
      have hp := M.pays f.node
      rw [f.cut,List.length_append] at hp
      omega
    have hk := Nat.mul_le_mul_left (weight c) hs
    rw [encode,List.length_append,Codec.nat_length,Frame.word,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_add,Nat.mul_one] at he
    omega

end Machine
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

