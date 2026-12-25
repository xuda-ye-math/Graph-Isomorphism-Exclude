module

public import GIReduce.Bound.Ordinary.Table.Local.Recover

@[expose] public section

/-!
# Packet bounds for the two projected actions

The top packet repeats the original base generators. The local
packet stores one copy of the base list and the auxiliary list,
on a disjoint union no larger than the original joint domain.
Both packets use the same outer permutation.
-/

namespace GI.Faithful.Ordinary.Table.Local.Split

open GI.Tables

variable {G : Type} [Group G] {d s : ℕ} {R : Numbered d s G} (S : Split R)
    (w : Tables.Question d G)

theorem top_packet : (S.request w).topQuestion.measure ≤ w.measure R ^ 13 := by
  obtain ⟨hs, _, hq, hg, hl, hr⟩ := Table.inputs R w
  apply Size.intersection _ (w.problem.min_measure (addAuxiliary R w.extra))
  · exact (Nat.succ_le_succ S.top_le).trans hs
  · exact hq
  · simp only [TopQuestion.packet, Short.topQuestion, request, Table.request,
      Table.top, cover, List.length_map, head_length]
    exact (Nat.le_add_right _ _).trans hg
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · simp only [TopQuestion.packet, Short.topQuestion, request, Table.request,
      rebase, Faithful.Packet.rows, List.length_map, GeneratorCoset.project]
    exact hl
  · simp only [TopQuestion.packet, Short.topQuestion, request, Table.request,
      rebase, Faithful.Packet.rows, List.length_map, GeneratorCoset.project]
    exact hr

theorem local_packet : 16 + (S.request w).localPacket.encode.length ≤ w.measure R ^ 13 := by
  obtain ⟨_, _, hq, hg, hl, hr⟩ := Table.inputs R w
  apply Size.intersection _ (w.problem.min_measure (addAuxiliary R w.extra))
  · change S.t + w.extra.degree + 1 ≤ w.measure R
    have hs : s + w.extra.degree + w.problem.q + 2 ≤ w.measure R :=
      w.problem.header (addAuxiliary R w.extra)
    have ht := S.local_le
    omega
  · exact hq
  · rw [Short.localPacket, List.length_map]
    exact (S.auxiliary_length w.extra).le.trans hg
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · simp only [Short.localPacket, request, Table.request, rebase,
      Faithful.Packet.rows, List.length_map, GeneratorCoset.project]
    exact hl
  · simp only [Short.localPacket, request, Table.request, rebase,
      Faithful.Packet.rows, List.length_map, GeneratorCoset.project]
    exact hr

theorem length : (S.request w).measure ≤ w.measure R ^ 14 := by
  rw [Short.measure, Short.encode, List.length_append, ← Nat.add_assoc]
  exact Size.plus ((by decide : 2 ≤ 16).trans (w.problem.min_measure _))
    (S.top_packet w) ((Nat.le_add_left _ _).trans (S.local_packet w))

def fee (e : ℕ) :=
  w.measure R ^ (8 + e) + (S.request w).measure ^ (8 + e)

theorem fee_bound (e : ℕ) : S.fee w e ≤ w.measure R ^ Table.exponent e := by
  have hn : 2 ≤ w.measure R := (by decide : 2 ≤ 16).trans (w.problem.min_measure _)
  apply le_trans (Size.plus hn (le_refl _)
    ((Nat.pow_le_pow_left (S.length w) (8 + e)).trans_eq (pow_mul _ 14 (8 + e)).symm))
  apply Nat.pow_le_pow_right (by omega : 0 < w.measure R)
  unfold Table.exponent
  omega

end GI.Faithful.Ordinary.Table.Local.Split
