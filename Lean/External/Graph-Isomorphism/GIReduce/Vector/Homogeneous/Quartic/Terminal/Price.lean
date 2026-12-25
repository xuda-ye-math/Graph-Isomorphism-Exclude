module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Recover

@[expose] public section

/-!
# Pricing the full-preimage request

The cover generators, invisible relations and cyclic lifts have
quadratic length. The blockwise insertion of every hidden generator
still fits the existing cubic allowance for each coset.
-/

namespace GI.Vector.Homogeneous.Terminal.Hint

open GI.Faithful GI.Tables GI.Faithful.Ordinary

variable {G L : Type} [Group G] [Group L] {k s d : ℕ}
    {R : Numbered k s G} {μ : G →* L}
    (H : Hint d R μ) (w : Tables.Question k G) (h : Small d w)

theorem letters_length : (H.letters w).length ≤ w.problem.q * s^2 := by
  rw [letters,Wreath.kerGenerators_length,productGenerators,List.length_append,
    List.length_map,List.length_map,List.length_nil,Nat.add_zero]
  exact Nat.mul_le_mul_left _ (Fibers.compress_length _ _)

theorem send_length (a : GeneratorCoset w.problem.Source) (ha : a.generators.length ≤ w.measure R) :
    (H.send w a).generators.length ≤ w.measure R ^ 3 := by
  obtain ⟨hs,_,hq,_⟩ := Table.inputs R w
  have hb := Nat.pow_le_pow_left ((Nat.le_succ _).trans hs) 2
  have hc := Nat.mul_le_mul hq (le_refl (w.measure R ^ 2))
  rw [Nat.succ_mul,← pow_succ'] at hc
  simp only [send,saturate,GeneratorCoset.project,List.length_map,List.length_append]
  rw [Nat.add_comm]
  exact (Nat.add_le_add ((H.letters_length w).trans (Nat.mul_le_mul_left _ hb))
    (ha.trans (Nat.le_self_pow (by decide) _))).trans hc

theorem sent :
    (H.send w w.problem.left).generators.length ≤ w.measure R ^ 3 ∧
    (H.send w w.problem.right).generators.length ≤ w.measure R ^ 3 := by
  have hl := w.problem.lists_le (addAuxiliary R w.extra)
  exact ⟨H.send_length w _ ((Nat.le_add_right _ _).trans hl),
    H.send_length w _ ((Nat.le_add_left _ _).trans hl)⟩

theorem packed (l : List G) : (compress R l).length ≤ w.measure R ^ 2 :=
  (length _ _).trans (Nat.pow_le_pow_left ((Nat.le_succ _).trans (Table.inputs R w).1) 2)

theorem top_packet : (H.request w h).topQuestion.measure ≤ w.measure R^13 := by
  obtain ⟨hs,_,hq,_⟩ := Table.inputs R w
  apply Size.intersection_quadratic _ (w.problem.min_measure (addAuxiliary R w.extra)) hs hq
  · simp only [TopQuestion.packet,Short.topQuestion,request,top,cover,List.length_map]
    exact packed w _
  · simp only [TopQuestion.packet,Short.topQuestion,request,top,cover,List.length_map]
    exact packed w _
  · simp only [TopQuestion.packet,Short.topQuestion,request,top,cover,List.length_map]
    exact packed w _
  · simp only [TopQuestion.packet,Short.topQuestion,request,Faithful.Packet.rows,
      List.length_map,GeneratorCoset.project]
    exact (H.sent w).1
  · simp only [TopQuestion.packet,Short.topQuestion,request,Faithful.Packet.rows,
      List.length_map,GeneratorCoset.project]
    exact (H.sent w).2

theorem local_packet :
    16 + (H.request w h).localPacket.encode.length ≤ w.measure R^13 := by
  obtain ⟨_,hs,hq,hg,_⟩ := Table.inputs R w
  apply Size.intersection _ (w.problem.min_measure (addAuxiliary R w.extra))
  · exact hs
  · exact hq
  · rw [Short.localPacket,List.length_map]
    exact (Nat.le_add_left _ _).trans hg
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · simp only [Short.localPacket,request,Faithful.Packet.rows,List.length_map,GeneratorCoset.project]
    exact (H.sent w).1
  · simp only [Short.localPacket,request,Faithful.Packet.rows,List.length_map,GeneratorCoset.project]
    exact (H.sent w).2

theorem measure : (H.request w h).measure ≤ w.measure R^14 := by
  rw [Short.measure,Short.encode,List.length_append,← Nat.add_assoc]
  exact Size.plus ((by decide : 2 ≤ 16).trans (w.problem.min_measure _))
    (H.top_packet w h) ((Nat.le_add_left _ _).trans (H.local_packet w h))

def fee (e : ℕ) :=
  w.measure R^(3+e) + (H.request w h).measure^(8+e)

theorem fee_bound (e : ℕ) : H.fee w h e ≤ w.measure R^(Table.exponent e) :=
  Size.plus ((by decide : 2 ≤ 16).trans (w.problem.min_measure _)) (le_refl _)
    ((Nat.pow_le_pow_left (H.measure w h) _).trans_eq (pow_mul _ 14 (8+e)).symm)

end GI.Vector.Homogeneous.Terminal.Hint
