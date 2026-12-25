module

public import GIReduce.Bound.Ordinary.Plain.Transfer

@[expose] public section

/-!
# Encoded length and cost of the trivial-top conversion

The bounds count both packets, including the outer rows in the
zero-point packet, and the returned prefix on arbitrary answers.
-/

namespace GI.Faithful.Ordinary.Plain

open GI.Tables GI.Bound

variable {d : ℕ} (x : Input d) (hd : 5 ≤ d)

theorem top_packet : (request x hd).topQuestion.measure ≤ x.measure^13 := by
  have hn := x.min_measure
  have hl := x.lists_le
  apply Size.intersection _ hn
  · exact (by decide : 0+1 ≤ 16).trans hn
  · exact (by decide : 1+1 ≤ 16).trans hn
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · simp only [TopQuestion.packet,Short.topQuestion,request,Packet.rows,List.length_map,
      GeneratorCoset.project]
    exact (Nat.le_add_right _ _).trans (hl.trans (Nat.le_self_pow (by decide) _))
  · simp only [TopQuestion.packet,Short.topQuestion,request,Packet.rows,List.length_map,
      GeneratorCoset.project]
    exact (Nat.le_add_left _ _).trans (hl.trans (Nat.le_self_pow (by decide) _))

theorem local_packet : 16 + (request x hd).localPacket.encode.length ≤ x.measure^13 := by
  have hn := x.min_measure
  have hl := x.lists_le
  apply Size.intersection _ hn
  · exact x.header.1
  · exact (by decide : 1+1 ≤ 16).trans hn
  · rw [Short.localPacket,List.length_map]
    exact x.header.2.1
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · simp only [Short.localPacket,request,Packet.rows,List.length_map,GeneratorCoset.project]
    exact (Nat.le_add_right _ _).trans (hl.trans (Nat.le_self_pow (by decide) _))
  · simp only [Short.localPacket,request,Packet.rows,List.length_map,GeneratorCoset.project]
    exact (Nat.le_add_left _ _).trans (hl.trans (Nat.le_self_pow (by decide) _))

theorem length : (request x hd).measure ≤ x.measure^14 := by
  rw [Short.measure,Short.encode,List.length_append,← Nat.add_assoc]
  exact Size.plus ((by decide : 2 ≤ 16).trans x.min_measure) (top_packet x hd)
    ((Nat.le_add_left _ _).trans (local_packet x hd))

theorem degree_length : (request x hd).measure ≤ (x.degree+2)^70 :=
  (length x hd).trans ((Nat.pow_le_pow_left (x.compressed_size x.compact) _).trans_eq
    (pow_mul _ 5 14).symm)

theorem truncate_length (z : (request x hd).Reply) {a : GeneratorCoset (request x hd).Source}
    (h : truncate x hd z = some a) : a.generators.length ≤ (request x hd).measure^8 := by
  obtain ⟨y,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.length_take]
  exact Nat.min_le_left _ _

def fee (e : ℕ) := x.measure^(1+e) + (request x hd).measure^(8+e)

def exponent (e : ℕ) := max (1+e) (14*(8+e)) + 1

theorem fee_bound (e : ℕ) : fee x hd e ≤ x.measure^(exponent e) :=
  Size.plus ((by decide : 2 ≤ 16).trans x.min_measure) (le_refl _)
    ((Nat.pow_le_pow_left (length x hd) _).trans_eq (pow_mul _ 14 (8+e)).symm)

end GI.Faithful.Ordinary.Plain
