module

public import GIReduce.Bound.LogSquared.Wide.Acquire

@[expose] public section

/-!
# The transmitted size depends only on the two bases and the row count

No bound on the two original coset lists appears in this estimate.
Reading and reducing those lists is charged separately by the sender.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G L : Type} [Group G] [Group L] {d D q k s : ℕ} {μ : G →* L}

open GI.Tables
variable (r : Short D) {N : ℕ}

structure Header (N : ℕ) : Prop where
  min : 16 ≤ N
  top : r.J.degree+1 ≤ N
  base : r.B.degree+1 ≤ N
  rows : r.q+1 ≤ N
  generators : r.J.cover.generators.length ≤ N
  relations : r.J.cover.relations.length ≤ N
  cyclic : r.J.cyclicLifts.length ≤ N
  other : r.B.gens.length ≤ N

variable (h : Header r N)
include h

theorem degree_le : r.sourceDegree ≤ N^3 := by
  have ha := Nat.mul_le_mul ((Nat.le_succ _).trans h.rows) h.top
  have hb := Nat.mul_le_mul ((Nat.le_succ _).trans h.rows) h.base
  have hc := Nat.mul_le_mul_left (N*N) ((by decide : 2 ≤ 16).trans h.min)
  rw [Nat.mul_succ] at ha hb
  rw [Short.sourceDegree,Short.topDegree,Short.localDegree,pow_succ N 2,pow_two]
  omega

theorem packed_measure : (pack r).measure ≤ N^42 := by
  have hN := h.min.trans (Nat.le_self_pow (by decide : 3 ≠ 0) N)
  have hi := Nat.le_self_pow (by decide : 3 ≠ 0) N
  have hl (x : GeneratorCoset r.Source) : (small r x).generators.length ≤ (N^3)^3 :=
    (Fibers.compress_length r.numbered x.generators).trans
      ((Nat.pow_le_pow_left (degree_le r h) 2).trans
        (Nat.pow_le_pow_right (by omega : 0 < N^3) (by decide)))
  have ht : (pack r).topQuestion.measure ≤ (N^3)^13 := by
    apply Size.intersection _ hN (h.top.trans hi) (h.rows.trans hi)
    · simp only [TopQuestion.packet,Short.topQuestion,pack,List.length_map]
      exact h.generators.trans hi
    · simp only [TopQuestion.packet,Short.topQuestion,pack,List.length_map]
      exact h.relations.trans hi
    · simp only [TopQuestion.packet,Short.topQuestion,pack,List.length_map]
      exact h.cyclic.trans hi
    · simp only [TopQuestion.packet,Short.topQuestion,pack,Faithful.Packet.rows,
        GeneratorCoset.project,List.length_map]
      exact hl _
    · simp only [TopQuestion.packet,Short.topQuestion,pack,Faithful.Packet.rows,
        GeneratorCoset.project,List.length_map]
      exact hl _
  have hb : 16 + (pack r).localPacket.encode.length ≤ (N^3)^13 := by
    apply Size.intersection _ hN (h.base.trans hi) (h.rows.trans hi)
    · simp only [Short.localPacket,pack,List.length_map]
      exact h.other.trans hi
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · simp only [Short.localPacket,pack,Faithful.Packet.rows,GeneratorCoset.project,List.length_map]
      exact hl _
    · simp only [Short.localPacket,pack,Faithful.Packet.rows,GeneratorCoset.project,List.length_map]
      exact hl _
  rw [Short.measure,Short.encode,List.length_append,← Nat.add_assoc,
    show 42 = 3*14 by decide,pow_mul]
  exact Size.plus ((by decide : 2 ≤ 16).trans hN) ht ((Nat.le_add_left _ _).trans hb)

end GI.LogSquared.Wide
