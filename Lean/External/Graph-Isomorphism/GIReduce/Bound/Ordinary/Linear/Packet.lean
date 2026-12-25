module

public import GIReduce.Bound.Ordinary.Linear.Pure

@[expose] public section

/-!
# Length of a pure top request

The local packet still carries the outer permutations, even though
there are no auxiliary letters. Its size is counted separately.
-/

namespace GI.Faithful.TopQuestion

open GI.Tables GI.Faithful.Layer

variable {d : ℕ} (t : TopQuestion d)

theorem attach_remove (a : GeneratorCoset t.Source) :
    (a.project t.attach).project t.remove = a := by
  simp only [GeneratorCoset.project,List.map_map]
  rw [show t.remove ∘ t.attach = id from funext t.retract,List.map_id]
  rfl

theorem same_packet : t.pureTop.topQuestion.packet = t.packet := by
  have hl : t.pureTop.topQuestion.left = t.left := t.attach_remove _
  have hr : t.pureTop.topQuestion.right = t.right := t.attach_remove _
  rw [packet,hl,hr]
  rfl

theorem local_packet :
    16 + t.pureTop.localPacket.encode.length ≤ t.measure^13 := by
  have hm := t.min_measure
  have hl := t.lists_le
  have hd := t.degree_le
  apply Size.intersection _ hm
  · exact (by decide : 0+1 ≤ 16).trans hm
  · change t.q + 1 ≤ t.measure
    omega
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · simp only [Short.localPacket,Packet.rows,GeneratorCoset.project,List.length_map,pureTop]
    exact (Nat.le_add_right _ _).trans (hl.trans (Nat.le_self_pow (by decide) _))
  · simp only [Short.localPacket,Packet.rows,GeneratorCoset.project,List.length_map,pureTop]
    exact (Nat.le_add_left _ _).trans (hl.trans (Nat.le_self_pow (by decide) _))

theorem pure_length : t.pureTop.measure ≤ t.measure^14 := by
  rw [Short.measure,Short.encode,List.length_append,← Nat.add_assoc,t.same_packet]
  exact Size.plus ((by decide : 2 ≤ 16).trans t.min_measure) (Size.one (le_refl t.measure))
    ((Nat.le_add_left _ _).trans t.local_packet)

variable {T : Slice t.J} {cap : ℕ} (p : Stairs cap T (.start t.J))

theorem before_length : (t.before p).pureTop.measure ≤ t.measure^(26*14) :=
  (t.before p).pure_length.trans
    ((Nat.pow_le_pow_left (t.segment_measure _ p.ascending) 14).trans_eq (pow_mul _ 26 14).symm)

end GI.Faithful.TopQuestion
