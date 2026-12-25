module

public import GIReduce.Bound.Cyclic.Quotient
public import GIReduce.Bound.Cyclic.Size
public import GIReduce.Table.One.Size

@[expose] public section

/-!
# Encoding an ordinary quotient question

A single copy of each new denominator generator is appended at each
position. The encoded bit length increases by a fixed power. The
logarithmic index promise keeps exactly the same exponent.
-/

namespace GI.Faithful.TopQuestion

open GI.Tables

variable {d N k : ℕ} (t : TopQuestion d)

theorem denominator_bound : t.denominator.length ≤ t.measure ^ 2 := by
  have hq := t.degree_le
  have hr := t.relation_bound 1
  rw [t.J.relations_length] at hr
  rw [t.denominator_length,sq]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem plain_measure : t.plain.measure ≤ t.measure ^ 13 := by
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have hd := t.degree_le
  have hr := t.relation_bound 1
  have hl := t.lists_le
  refine Size.intersection t.plain.packet t.min_measure ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change t.J.degree + 1 ≤ _
    omega
  · change t.q + 1 ≤ _
    omega
  · rw [packet,List.length_map]
    change t.J.cover.generators.length ≤ _
    omega
  · rw [packet,List.length_map]
    change (t.J.relations 1).length ≤ _
    omega
  · rw [packet,List.length_map,t.plain_empty]
    exact Nat.zero_le _
  · simp only [packet,Packet.rows,List.length_map]
    change (t.left.generators ++ t.denominator).length ≤ _
    rw [List.length_append]
    exact Size.plus h₂ (Size.one (by omega)) t.denominator_bound
  · simp only [packet,Packet.rows,List.length_map]
    change (t.right.generators ++ t.denominator).length ≤ _
    rw [List.length_append]
    exact Size.plus h₂ (Size.one (by omega)) t.denominator_bound

theorem plain_small (h : SmallIndex k N t) : SmallIndex k (N ^ 13) t.plain := by
  refine ⟨t.plain_measure.trans (Nat.pow_le_pow_left h.1 _),?_⟩
  rw [t.plain_log]
  exact h.2.trans (Nat.pow_le_pow_left (Nat.add_le_add_left
    (Nat.clog_mono_right _ (Nat.le_self_pow (by decide) _)) _) _)

theorem recover_length {r : t.plain.Reply} (hr : t.plain.Good r)
    {p : GeneratorCoset (t.Source × t.Source)} (hp : (t.recover r).answer = some p) :
    p.generators.length ≤ t.measure ^ 56 := by
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hp
  have hu := Adjust.liftPair_length t.denominator t.left t.right
    (RightAction.ofPerm t.faithful) (List.finRange t.points)
    (by rw [RightAction.toPerm_ofPerm]; exact t.faithful_injective) List.mem_finRange z
  rw [List.length_finRange,Fintype.card_fin] at hu
  apply hu.trans
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have hq := Size.add h₂ t.points_bound t.points_bound
  have hgen := (hr.2 z hz).trans (Nat.pow_le_pow_left t.plain_measure 4)
  rw [← pow_mul] at hgen
  have hl := t.lists_le
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂
    (Size.plus h₂ hgen (Size.one (by omega))) (Size.one (by omega)))
    (Size.mul (Size.one h₂) t.denominator_bound))
    (Size.mul (Size.one h₂) (Size.mul hq hq))

end GI.Faithful.TopQuestion
