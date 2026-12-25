module

public import GIModel.Encoding
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bit lengths of all legal graph presentations

The bounds include all length headers and the order of the instance.
They do not assume a preferred ordering of any adjacency list.
-/

namespace GI

variable {n d : Nat} {r s : Rows n} {G H : SimpleGraph (Fin n)}

theorem row_length_le (xs : List (Fin n)) (hd : xs.length ≤ d) :
    ((Codec.label n).list.put xs).length ≤ d + 1 + d * (n + 1) := by
  apply le_trans ((Codec.label n).list_length_le xs (n + 1) ?_)
  · exact Nat.add_le_add (Nat.add_le_add_right hd 1) (Nat.mul_le_mul_right _ hd)
  · intro x _
    rw [Codec.label_length]
    omega

theorem Presents.encode_length_le (hr : Presents r G) (hG : DegreeBound G d) :
    ((Codec.rows n).put r).length ≤
      n + 1 + n * (min n d + 1 + min n d * (n + 1)) := by
  apply Codec.vector_length_le (Codec.label n).list r
  intro i
  apply row_length_le
  refine le_min ?_ ?_
  · simpa using (hr i).1.length_le_card
  · rw [hr.length]
    exact hG i

theorem Presents.encode_length (hr : Presents r G) :
    ((Codec.rows n).put r).length ≤ n + 1 + n * (n + 1 + n * (n + 1)) := by
  apply Codec.vector_length_le (Codec.label n).list r
  intro i
  apply row_length_le
  simpa using (hr i).1.length_le_card

theorem input_length_eq (r s : Rows n) :
    (encodeInput r s).length = n + 1 +
      (((Codec.rows n).put r).length + ((Codec.rows n).put s).length) := by
  simp [encodeInput, Codec.rowPair, Codec.pair]

theorem GraphEncoding.length_le {w : Bits} (h : GraphEncoding G H w) :
    w.length ≤ 3 * (n + 1) ^ 3 := by
  obtain ⟨r, s, hr, hs, rfl⟩ := h
  rw [input_length_eq]
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add hr.encode_length hs.encode_length) _) ?_
  have add : 3 * (n + 1) ^ 3 =
      n + 1 + ((n + 1 + n * (n + 1 + n * (n + 1))) +
        (n + 1 + n * (n + 1 + n * (n + 1)))) + (n ^ 3 + 5 * n ^ 2 + 4 * n) := by
    ring
  rw [add]
  exact Nat.le_add_right _ _

theorem GraphEncoding.length_ge {w : Bits} (h : GraphEncoding G H w) : n + 1 ≤ w.length := by
  obtain ⟨r, s, _, _, rfl⟩ := h
  rw [input_length_eq]
  exact Nat.le_add_right _ _

theorem output_length_le (ans : Option (Equiv.Perm (Fin n))) :
    ((Codec.answer n).put ans).length ≤ (n + 1) ^ 2 + 1 := by
  apply le_trans (Codec.answer_length_le ans)
  exact le_of_eq (by ring)

end GI
