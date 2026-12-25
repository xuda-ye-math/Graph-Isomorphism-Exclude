module

public import GIReduce.Bound.Height.AlignedTables.Quartic.Common.Effective.Job

@[expose] public section

/-!
# Common comparison lengths before and after compression

The kernel list of the restricted top is the only nontrivial new
generator list before compression. The same bound applies to every
packet that passes the two tests, independently of correctness.
-/

namespace GI.Faithful.Linked.CommonData.Job

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable (J : Job) (hU : J.First) (hV : J.Second)

noncomputable abbrev pair := J.C.comparison J.T J.U J.V hU hV

noncomputable abbrev raw :=
  (J.C.board J.T J.U hU).listPairs (J.C.board J.T J.V hV)
    (J.C.subgroupNumbering J.U) (J.C.subgroupNumbering J.V) J.C.numbered

theorem raw_length : (J.raw hU hV).length ≤ 6 * J.width^2 := by
  let M := J.firstProjection hU
  let N := J.secondProjection hV
  have he : (J.raw hU hV).length = M.base.gens.length + N.kernel.length := by
    simp only [raw,Panel.listPairs,Panel.matched,productGenerators,List.length_append,
      List.length_map,List.length_nil,zero_add]
    rfl
  rw [he]
  apply (Nat.add_le_add M.degree N.kernel_length).trans
  have hs : J.s ≤ J.width := Nat.le_add_right _ _
  rw [Nat.add_comm J.s J.width]
  calc
    _ ≤ J.width^2 + (J.width^2 + (J.width + J.width)*(J.width + J.width)) :=
      Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul
        (Nat.add_le_add_left hs _) (Nat.add_le_add_left hs _)) _) _
    _ = 6 * J.width^2 := by ring

theorem pair_length :
    (J.pair hU hV).generators.length ≤ (J.width+J.width)^2 :=
  Numbered.reduced_bound _

theorem pair_top_length : (J.pair hU hV).numbered.gens.length ≤ J.s^2 :=
  J.C.numbered.reduced_bound

theorem base_four :
    16 ≤ J.base^4 ∧ (J.width+J.width)^2 ≤ J.base^4 := by
  have h : J.width + J.width ≤ J.base^2 := by unfold base; nlinarith
  exact ⟨Nat.pow_le_pow_left (Nat.le_add_left 2 _) 4,
    (Nat.pow_le_pow_left h 2).trans (pow_mul J.base 2 2).ge⟩

theorem pair_width : (J.pair hU hV).width ≤ J.base^4 := by
  have hs : J.s ≤ J.width := Nat.le_add_right _ _
  have hn : J.n ≤ J.width := Nat.le_add_left _ _
  have hk := J.rows_le.trans hn
  have h : J.width + J.width + 1 ≤ J.base^4 := by
    exact (show J.width + J.width + 1 ≤ J.base^2 by unfold base; nlinarith).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
  have hw : J.width^2 ≤ J.base^4 :=
    (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2).trans J.base_four.2
  apply ((J.pair hU hV).diagonal 1 1).width_le J.base_four.1 h
  · exact (Nat.add_le_add_right (hs.trans (Nat.le_add_right _ _)) _).trans h
  · exact (Nat.add_le_add_right (hk.trans (Nat.le_add_right _ _)) _).trans h
  · have hn' : J.n * J.n ≤ J.width^2 := by rw [sq]; exact Nat.mul_le_mul hn hn
    have hp : J.width^2 + 1 ≤ J.base^4 := by unfold base; nlinarith
    exact (Nat.add_le_add_right hn' _).trans hp
  · exact (J.pair_length hU hV).trans J.base_four.2
  exact (J.pair_top_length hU hV).trans ((Nat.pow_le_pow_left hs _).trans hw)

end GI.Faithful.Linked.CommonData.Job
