module

public import GIReduce.Bound.Window.Packet

@[expose] public section

/-!
# Sizes before compression in the direct solver adapter

The estimated call packet includes a full vector of binary marks.
The kernel and the mapped generators supplied by the string answer
are both charged in the uncompressed list.
-/

namespace GI.Faithful.Window

open GI.Tables

variable {d : ℕ} (x : Input d)

theorem task_length : (task x).gens.length ≤ 2 * (task x).n := by
  rw [task,List.length_map]
  exact source_length x

theorem task_bits : (task x).encode.length ≤ (task x).size^11 :=
  (task x).request_size (task_length x)

theorem degree_le : x.degree ≤ (task x).size := by
  change x.degree ≤ 16 + x.degree * x.degree
  rw [← sq]
  exact (Nat.le_self_pow (by decide) _).trans (Nat.le_add_left _ _)

theorem kernel_size : (restricted x).kernel.length ≤ (task x).size^6 := by
  have h := (task x).small
  have h₂ : 2 ≤ (task x).size := by omega
  have hn := Size.one ((Nat.le_succ _).trans (task x).degree)
  have hm := (source_length x).trans (Size.mul (Size.one h₂) hn)
  apply (Lifts.kernelList_length (Wreath.square x.cover.group.subtype) (MonoidHom.id _)
    (Wreath.square_injective _ x.cover.group.subtype_injective)
    (action x) (source x).generators).trans
  have hc : x.degree + x.degree ≤ (task x).size := by
    change x.degree + x.degree ≤ 16 + x.degree*x.degree
    rcases le_total 2 x.degree with h|h
    · exact (two_mul x.degree).ge.trans
        ((Nat.mul_le_mul_right _ h).trans (Nat.le_add_left _ _))
    omega
  exact Size.up h₂ (Size.plus h₂ hm (Size.mul (Size.add h₂ hn (Size.one hc))
    (Size.add h₂ (Size.one hc) hn))) (by decide)

theorem first_length {r : (task x).Reply} (hr : (task x).Valid r)
    {z : GeneratorCoset x.cover.group} (hz : first x r = some z) :
    z.generators.length ≤ (task x).size^7 := by
  have hn := (task x).small
  cases r with
  | none => contradiction
  | some b =>
    cases Option.some.inj hz
    change (List.map _ (List.map _ b.generators ++ _)).length ≤ _
    rw [List.length_map,List.length_append,List.length_map]
    exact Size.plus (by omega) ((hr.2 b rfl).trans (task x).count) (kernel_size x)

theorem setup_bound : (task x).setup ≤ (task x).size^9 := by
  have hn := (task x).small
  have h₂ : 2 ≤ (task x).size := by omega
  have h := (by decide : 100 ≤ 16^2).trans (Nat.pow_le_pow_left hn 2)
  have hm := (task_length x).trans (Size.mul (Size.one h₂)
    (Size.one ((Nat.le_succ _).trans (task x).degree)))
  exact Size.plus h₂ (Size.mul h (Nat.pow_le_pow_left (task x).degree 6))
    (Size.mul (Size.mul ((by decide : 60 ≤ 100).trans h) hm)
      (Nat.pow_le_pow_left (task x).degree 2))

end GI.Faithful.Window
