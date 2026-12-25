module

public import GIMachine.First.Affine.Radical.Walk
public import GIMachine.First.Affine.Refine.Packet

@[expose] public section

/-!
# Size of a radical frame

The current common centralizer precedes the base and the ordered
column markers. A node has at most the square of the degree many
generators. The count bound from the walk controls the outer list.
-/

namespace GI.RAM.First.Affine.RadicalRun

open Formula GI.Tables.Fixed

variable {d k a : ℕ} {x : ImageTask d k}

def frame (s : Radical.State x a) := node s.current ++ profile s

def limit (n : ℕ) :=
  Image.capacity n + (Image.capacity n + (rounds n + 1 + rounds n * Image.capacity n))

theorem frame_bound (s : Radical.State x a) (h : s.columns.length ≤ rounds x.b) :
    (frame s).length ≤ limit x.b := by
  have hm : (markers s).length ≤ rounds x.b := by rw [markers, List.length_map]; exact h
  rw [frame, profile, List.length_append, List.length_append]
  refine Nat.add_le_add (Refine.node_size _) (Nat.add_le_add (Refine.node_size _) ?_)
  apply ((Codec.permutation x.b).list.list_length_le (markers s)
    (Image.capacity x.b) (fun l hl => ?_)).trans
  · exact Nat.add_le_add (Nat.add_le_add_right hm _) (Nat.mul_le_mul_right _ hm)
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hl
    exact Refine.node_size c.upper

theorem walk_bound (D : Joint.Locator d a 0) (x : ImageTask d k) (i : ℕ)
    (hi : i ≤ rounds x.b) : (frame (walk D x i)).length ≤ limit x.b :=
  frame_bound _ ((count D x i).trans hi)

variable {α : Type} {Γ : Context α} {n : α → ℕ}

theorem rounds_num (h : Num Γ n) : Num Γ (fun i => rounds (n i)) := by
  have q := (h.mul h).add (Num.const _ 1)
  exact (q.mul q).congr (fun _ => by simp only [rounds, pow_two])

theorem limit_num (h : Num Γ n) : Num Γ (fun i => limit (n i)) := by
  have size := Atom.Probe.space_num h (h.mul h)
  have k := rounds_num h
  exact size.add (size.add ((k.add (Num.const _ 1)).add (k.mul size)))

end GI.RAM.First.Affine.RadicalRun
