module

public import GIMachine.First.Affine.Refine.Packet

@[expose] public section

/-!
# Size and endpoints of the recorded subgroup series

Every leaf contributes one upper list and uses at least one rank.
Consequently each recorded list and the number of recorded lists
are bounded by the square of the permutation degree.
-/

namespace GI.RAM.First.Affine.Refine

open GI.Tables.Fixed Image

variable {d k : ℕ} {x : ImageTask d k} {B U : Node x} (T : Prefix B U)

theorem chain_length : (chain T).length ≤ U.rank - B.rank := by
  induction T with
  | @one B U h =>
    exact Nat.sub_pos_of_lt (B.rank_mono U h.strict)
  | @join B M U low high hl hh =>
    have := B.rank_mono M low.strict
    have := M.rank_mono U high.strict
    rw [chain, List.length_append]
    omega

theorem chain_bound : (chain T).length ≤ x.b * x.b :=
  (chain_length T).trans ((Nat.sub_le _ _).trans (by rw [← pow_two]; exact U.rank_bound))

theorem chain_last : (chain T).getLast? = some (visible U) := by
  induction T with
  | one => rfl
  | join low high _ hh =>
    have ne : chain high ≠ [] := by
      intro h
      rw [h] at hh
      contradiction
    rw [chain, List.getLast?_append_of_ne_nil _ ne, hh]

theorem chain_snoc : (chain T).dropLast ++ [visible U] = chain T :=
  List.dropLast_append_getLast? _ (chain_last T)

theorem chain_mem (l) (hl : l ∈ chain T) :
    ∃ M : Node x, B.group < M.group ∧ M.group ≤ U.group ∧ l = visible M := by
  induction T with
  | @one B U h =>
    exact ⟨U,h.strict,le_rfl,List.mem_singleton.mp hl⟩
  | join low high il ih =>
    rcases List.mem_append.mp hl with h | h
    · obtain ⟨M,lo,hi,e⟩ := il h
      exact ⟨M,lo,hi.trans high.strict.le,e⟩
    · obtain ⟨M,lo,hi,e⟩ := ih h
      exact ⟨M,low.strict.trans lo,hi,e⟩

theorem series_size :
    (series T).length ≤ x.b*x.b + 1 + x.b*x.b * capacity x.b := by
  apply ((Codec.permutation x.b).list.list_length_le (chain T) (capacity x.b) ?_).trans
  · exact Nat.add_le_add (Nat.add_le_add_right (chain_bound T) _)
      (Nat.mul_le_mul_right _ (chain_bound T))
  intro l hl
  obtain ⟨M,_,_,rfl⟩ := chain_mem T l hl
  exact node_size M

end GI.RAM.First.Affine.Refine
