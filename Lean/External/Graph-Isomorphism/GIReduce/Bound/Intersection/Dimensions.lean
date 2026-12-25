module

public import GIReduce.Bound.Intersection.Diagonal
public import GIReduce.Bound.Small.Projection

@[expose] public section

/-!
# Sizes of the restricted lift computations

Only packets of the short request appear in these estimates. We include
the kernel generators created by the stabilizer chains, the list of pairs
and the final list after pulling back a successful diagonal answer.
-/

namespace GI.Faithful

theorem Packet.generators_le (p : Packet) : p.groups.1.length ≤ p.encode.length := by
  simp only [encode, List.length_append, bodyCodec, groupsCodec, Codec.pair, Codec.list,
    Codec.nat_length]
  omega

namespace Short

variable {d : ℕ} (r : Short d)

theorem lists_le : r.left.generators.length + r.right.generators.length ≤ r.measure := by
  have h := le_trans r.topQuestion.lists_le r.top_le
  simpa only [topQuestion, GeneratorCoset.project, List.length_map] using h

theorem local_length : r.localGens.length ≤ r.measure ^ 2 := by
  have hl : r.B.gens.length + r.q ≤ r.measure := by
    have hg : r.B.gens.length ≤ r.localPacket.encode.length := by
      simpa only [localPacket, List.length_map] using r.localPacket.generators_le
    have ht : r.q ≤ r.topQuestion.packet.encode.length :=
      le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) r.topQuestion.packet.header)
    rw [measure, encode, List.length_append]
    omega
  rw [localGens, Wreath.generators_length, Nat.pow_two]
  exact Nat.mul_le_mul (by omega) hl

theorem domain_pair :
    r.topDegree ≤ r.measure ^ 2 ∧ r.localDegree ≤ r.measure ^ 2 := by
  have ht : r.J.degree + r.q + 2 ≤ r.measure := le_trans r.topQuestion.degree_le r.top_le
  have hl := r.local_le
  rw [topDegree, localDegree, Nat.pow_two,
    Nat.add_comm r.q (r.q * r.J.degree), Nat.add_comm r.q (r.q * r.B.degree),
    ← Nat.mul_succ, ← Nat.mul_succ]
  exact ⟨Nat.mul_le_mul (by omega) (by omega), Nat.mul_le_mul (by omega) (by omega)⟩

theorem lift_degrees :
    r.sourceDegree + r.topDegree ≤ r.measure ^ 3 ∧
    (r.sourceDegree + r.sourceDegree) + r.squareDegree ≤ r.measure ^ 3 := by
  obtain ⟨ht, hl⟩ := r.domain_pair
  have hn := Nat.mul_le_mul_left (r.measure ^ 2) r.min_measure
  change (r.topDegree + r.localDegree) + r.topDegree ≤ r.measure ^ 3 ∧
    (r.topDegree + r.localDegree + (r.topDegree + r.localDegree)) +
      (r.localDegree + r.localDegree) ≤ r.measure ^ 3
  rw [Nat.pow_succ r.measure 2]
  omega

theorem kernel_length (s : List r.Source) :
    (Lifts.compute r.onSource r.onTop r.onSource_injective r.onTop_injective r.first s).kernel.length
      ≤ s.length + r.measure ^ 6 := by
  apply le_trans (Lifts.kernelList_length r.onSource r.onTop r.onSource_injective r.first s)
  rw [show 6 = 3 + 3 from rfl, Nat.pow_add, Nat.add_comm r.topDegree r.sourceDegree]
  exact Nat.add_le_add_left (Nat.mul_le_mul r.lift_degrees.1 r.lift_degrees.1) _

theorem pull_length (p : GeneratorCoset (r.Source × r.Source)) :
    (r.computed.pull p).kernel.length ≤ p.generators.length + r.measure ^ 6 := by
  apply le_trans (Lifts.kernelList_length (Wreath.square r.onSource) r.square.action
    (Wreath.square_injective _ r.onSource_injective) (r.second.prodMap r.second) p.generators)
  rw [show 6 = 3 + 3 from rfl, Nat.pow_add, Nat.add_comm r.squareDegree]
  exact Nat.add_le_add_left (Nat.mul_le_mul r.lift_degrees.2 r.lift_degrees.2) _

variable {r : Short d} {z : GeneratorCoset r.Top}

theorem top_length (hz : r.topQuestion.Good (some z)) :
    z.generators.length ≤ r.measure ^ 4 :=
  le_trans (hz.2 _ rfl) (Nat.pow_le_pow_left r.top_le _)

theorem paired_length (hz : r.topQuestion.Good (some z)) :
    (r.paired r.computed z).generators.length ≤ r.measure ^ 7 := by
  have hl : r.computed.left.kernel.length ≤ r.left.generators.length + r.measure ^ 6 :=
    r.kernel_length _
  have hr : r.computed.right.kernel.length ≤ r.right.generators.length + r.measure ^ 6 :=
    r.kernel_length _
  have hm := r.lists_le
  have hn := r.min_measure
  have ht := le_trans (top_length hz)
    (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 6))
  have hu := Nat.le_self_pow (by decide : 6 ≠ 0) r.measure
  have hv := Nat.mul_le_mul_left (r.measure ^ 6) hn
  simp only [paired, Paired.liftPair, productGenerators, List.length_append, List.length_map]
  rw [Nat.pow_succ r.measure 6]
  omega

theorem restore_length (hz : r.topQuestion.Good (some z))
    (ans : (r.diagonalInput r.computed z).Reply)
    (ha : (r.diagonalInput r.computed z).Good ans)
    (a : GeneratorCoset r.Source) (he : r.restore r.computed z ans = some a) :
    a.generators.length ≤ r.measure ^ 8 := by
  cases ans with
  | none => contradiction
  | some b =>
    have hb : b.generators.length ≤ r.measure ^ 6 := by
      apply le_trans (ha.2 _ rfl)
      change r.squareDegree ^ 2 ≤ _
      rw [show 6 = 3 * 2 from rfl, Nat.pow_mul]
      exact Nat.pow_le_pow_left (le_trans (Nat.le_add_right _ _) r.square_le) _
    have hp := r.pull_length (r.paired r.computed z)
    have hj := paired_length hz
    have hn := r.min_measure
    have hu := Nat.pow_le_pow_right (by omega : 0 < r.measure) (by decide : 6 ≤ 7)
    have hv := Nat.mul_le_mul_left (r.measure ^ 7) hn
    cases Option.some.inj he
    simp only [GeneratorCoset.project, Lifts.pull, List.length_append, List.length_map]
    change b.generators.length + (r.computed.pull (r.paired r.computed z)).kernel.length ≤ _
    rw [Nat.pow_succ r.measure 7]
    omega

end Short

end GI.Faithful
