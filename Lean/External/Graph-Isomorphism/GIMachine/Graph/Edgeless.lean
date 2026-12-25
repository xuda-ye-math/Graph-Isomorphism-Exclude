module

public import GIMachine.Perm.Identity
public import GIModel.Lengths
public import GIModel.MainStatements

@[expose] public section

/-!
# A complete bit program for the zero-degree case

The program reads only the order, then writes the identity as a positive
answer. This is a promise algorithm for the edgeless case. Input loading
is charged even though the body skips all adjacency lists.
-/

namespace GI

theorem edgeless_of_degree_zero {n : Nat} {G : SimpleGraph (Fin n)} (h : DegreeBound G 0)
    (i j : Fin n) : ¬ G.Adj i j := by
  intro e
  have hpos : 0 < (G.neighborSet i).ncard :=
    Set.ncard_pos (s := G.neighborSet i) |>.mpr ⟨j, e⟩
  exact Nat.not_lt_of_le (h i) hpos

theorem correct_identity_zero {n : Nat} (G H : SimpleGraph (Fin n))
    (hG : DegreeBound G 0) (hH : DegreeBound H 0) :
    Correct G H (some (Equiv.refl _)) := by
  intro i j
  exact iff_of_false (edgeless_of_degree_zero hG i j) (edgeless_of_degree_zero hH i j)

namespace RAM

def edgeless : Program := .seq (readUnary 0 2) emitIdentity

theorem edgeless_run {n : Nat} (rest : Bits) :
    RunsIn edgeless (Codec.nat.put n ++ rest) ((Codec.answer n).put (some (Equiv.refl _)))
      ((Codec.nat.put n ++ rest).length + (1 + (4 * n + 3) + identityCost n) +
        ((Codec.answer n).put (some (Equiv.refl _))).length) := by
  have h := (readUnary_exec (State.initial (Codec.nat.put n ++ rest))
    (show 0 ≠ 2 by decide) n rest rfl).seq
      (emitIdentity_exec _ n (by simp [State.initial]) (by simp [State.initial]) (by simp [State.initial]))
  exact ⟨_, _, h.halts, by simp [State.initial], le_rfl⟩

theorem identity_total_le (n : Nat) :
    (5 * n + 3) + (1 + (4 * n + 3) + identityCost n) + ((n + 1) ^ 2 + 1) ≤
      Budget 14 0 2 n 0 := by
  simp only [Budget, Nat.zero_mul, pow_zero, Nat.mul_one, identityCost]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add_left (entryCost_le n) _) _) _) _) ?_
  ring_nf
  omega

end RAM

theorem degree_zero_program (n : Nat) (G H : SimpleGraph (Fin n)) (input : Bits)
    (hG : DegreeBound G 0) (hH : DegreeBound H 0) (hw : GraphEncoding G H input) :
    Answers RAM.edgeless G H input (Budget 14 0 2 n 0) := by
  refine answers_iff.mpr ⟨_, correct_identity_zero G H hG hH, ?_⟩
  obtain ⟨r, s, hr, hs, rfl⟩ := hw
  have hlen : (encodeInput r s).length ≤ 5 * n + 3 := by
    rw [input_length_eq]
    have hr' := hr.encode_length_le hG
    have hs' := hs.encode_length_le hH
    simp only [Nat.min_zero, Nat.zero_mul, Nat.add_zero, Nat.mul_one] at hr' hs'
    omega
  exact (RAM.edgeless_run _).mono
    ((Nat.add_le_add (Nat.add_le_add_right hlen _) (output_length_le _)).trans
      (RAM.identity_total_le n))

end GI
