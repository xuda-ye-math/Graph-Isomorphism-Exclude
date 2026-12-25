module

public import GIReduce.Bound.Ordinary.Order
public import GIReduce.Bound.Cut.Blocks.Price

@[expose] public section

/-!
# Local work of the two ordinary adapters

The charge includes terminal decomposition, the raw lists before
sifting, the permutation coordinates used to convert them and a full
quadratic reply. Each record operation or paired sift has its own
polynomial allowance with the supplied absolute exponent.
-/

namespace GI.Faithful

open GI.Tables

variable {d : ℕ}

theorem Packet.relations_le (p : Packet) : p.groups.2.1.length ≤ p.encode.length := by
  simp only [Packet.encode,List.length_append,Packet.bodyCodec,Packet.groupsCodec,
    Codec.pair,Codec.list,Codec.nat_length]
  omega

namespace Short

variable (r : Short d)

theorem q_le_measure : r.q ≤ r.measure :=
  (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans r.local_le)

theorem ambient_lengths :
    r.J.cover.generators.length ≤ r.measure ∧ r.J.cover.relations.length ≤ r.measure ∧
      r.B.gens.length ≤ r.measure := by
  have ht := r.topQuestion.packet.generators_le
  have hr := r.topQuestion.packet.relations_le
  have hb := r.localPacket.generators_le
  rw [measure,encode,List.length_append]
  have h₁ : r.J.cover.generators.length ≤ r.topQuestion.packet.encode.length := by
    simpa only [TopQuestion.packet,topQuestion,List.length_map] using ht
  have h₂ : r.J.cover.relations.length ≤ r.topQuestion.packet.encode.length := by
    simpa only [TopQuestion.packet,topQuestion,List.length_map] using hr
  have h₃ : r.B.gens.length ≤ r.localPacket.encode.length := by
    simpa only [localPacket,List.length_map] using hb
  omega

theorem ambient_length : r.numbered.gens.length ≤ r.measure^4 := by
  have hm : 2 ≤ r.measure := (by decide : 2 ≤ 16).trans r.min_measure
  obtain ⟨hj,_,hb⟩ := r.ambient_lengths
  have hq := Size.one r.q_le_measure
  simp only [numbered,Wreath.generators_length,productGenerators,List.length_append,List.length_map]
  exact Size.mul hq (Size.plus hm (Size.plus hm (Size.one hj) (Size.one hb)) hq)

theorem relations_length : r.relations.length ≤ r.measure^2 := by
  simp only [relations,Wreath.kerGenerators_length,productGenerators,List.length_append,
    List.length_map,List.length_nil,Nat.add_zero,Nat.pow_two]
  exact Nat.mul_le_mul r.q_le_measure r.ambient_lengths.2.1

def conversionUnits :=
  (r.numbered.gens.length + r.relations.length +
    (r.left.generators.length + r.right.generators.length + 2) +
    (r.sourceDegree^2+1)) * (r.sourceDegree+2)^2

def conversionFee (e : ℕ) := r.conversionUnits * r.measure^e

theorem conversionUnits_bound : r.conversionUnits ≤ r.measure^16 := by
  have hm : 2 ≤ r.measure := (by decide : 2 ≤ 16).trans r.min_measure
  have hq := Size.plus hm r.ambient_length r.relations_length
  have hi := Size.plus hm (Size.one r.lists_le) (Size.one hm)
  have ht := (Nat.le_add_right _ _).trans r.source_le
  have ho := Size.plus hm (Size.mul ht ht) (Size.one (by omega : 1 ≤ r.measure))
  have hu := Size.mul (Size.plus hm (Size.plus hm hq hi) ho) (Size.mul r.source_le r.source_le)
  rw [conversionUnits,pow_two,pow_two]
  exact Size.up hm hu (by decide)

theorem conversionFee_bound (e : ℕ) : r.conversionFee e ≤ r.measure^(16+e) := by
  rw [conversionFee,pow_add]
  exact Nat.mul_le_mul_right _ r.conversionUnits_bound

end Short

namespace Terminal

variable {x : Input d} (t : Terminal x cutMonomial)

def conversionUnits :=
  terminalUnits x + (t.raw.length + t.allGens.length +
    (x.left.generators.length + x.right.generators.length + 2) +
    (x.degree^2+1)) * (x.degree+2)^2

def conversionFee (e : ℕ) := t.conversionUnits * (x.degree+2)^e

theorem conversionUnits_bound : t.conversionUnits ≤ (x.degree+2)^65 := by
  have hm : 2 ≤ x.degree+2 := by omega
  have hs := Nat.le_add_right x.degree 2
  have h₂ := Nat.pow_le_pow_left hs 2
  have h₃ := Nat.pow_le_pow_left hs 3
  have hraw := t.raw_length.trans (Size.plus hm h₃ h₂)
  have hq := Size.plus hm hraw (t.all_length.trans h₃)
  have hi := Size.plus hm (Size.plus hm (x.compact.2.2.1.trans h₂)
    (x.compact.2.2.2.trans h₂)) (Size.one hm)
  have ho := Size.plus hm h₂ (Size.one (by omega : 1 ≤ x.degree+2))
  have hu := Size.mul (Size.plus hm (Size.plus hm hq hi) ho) (le_refl ((x.degree+2)^2))
  unfold conversionUnits
  exact Size.up hm (Size.plus hm (terminalUnits_bound x) hu) (by decide)

theorem conversionFee_bound (e : ℕ) : t.conversionFee e ≤ (x.degree+2)^(65+e) := by
  rw [conversionFee,pow_add]
  exact Nat.mul_le_mul_right _ t.conversionUnits_bound

end Terminal
end GI.Faithful
