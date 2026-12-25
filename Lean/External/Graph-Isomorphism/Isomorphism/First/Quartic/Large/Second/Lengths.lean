module

public import Isomorphism.First.Quartic.Large.Second.Plan

@[expose] public section

/-!
# Packet bounds for the whole-frame calls

Top and restored cosets may use more generators than the final
compressed answer. Count their entries in the actual wire numbering.
-/

namespace GI.Quartic.Large.Whole

open GI.Faithful (Short Perm)
open GI.RAM.Formula (Poly)

def wires (N : ℕ) :=
  let m := Faithful.Payload.permBound (N^3)
  1 + (N^8 + 1 + N^8*m + m)

theorem poly_pow (e : ℕ) : Poly (fun n => n^e) :=
  ⟨1,e,fun n => by rw [Nat.one_mul]; exact Nat.pow_le_pow_left (by omega) _⟩

theorem wires_poly : Poly wires := by
  have h := poly_pow 3
  have c := Poly.const 1
  have m : Poly (fun n => Faithful.Payload.permBound (n^3)) :=
    (h.add c).add (h.mul (h.add c))
  exact c.add ((((poly_pow 8).add c).add ((poly_pow 8).mul m)).add m)

private theorem coset_size {s N : ℕ} (a : GeneratorCoset (Perm s))
    (hs : s ≤ N^3) (ha : a.generators.length ≤ N^8) :
    1 + ((Faithful.Payload.cosetCodec s).put a).length ≤ wires N := by
  have hp : Faithful.Payload.permBound s ≤ Faithful.Payload.permBound (N^3) := by
    unfold Faithful.Payload.permBound
    exact Nat.add_le_add (Nat.add_le_add_right hs _) (Nat.mul_le_mul hs (Nat.add_le_add_right hs _))
  have hl := (Codec.permutation s).list_length_le a.generators (Faithful.Payload.permBound s)
    (fun σ _ => Codec.permutation_length_le σ)
  change 1 + (((Codec.permutation s).list.put a.generators) ++
    ((Codec.permutation s).put a.rep)).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add_left (Nat.add_le_add
    (hl.trans (Nat.add_le_add (Nat.add_le_add_right ha _) (Nat.mul_le_mul ha hp)))
    ((Codec.permutation_length_le a.rep).trans hp)) _

variable {d N : ℕ} (r : Short d)

theorem reply_size (a : r.Reply) (ha : r.Good a) (hr : r.measure ≤ N) :
    (r.wireReply a).length ≤ wires N := by
  cases a with
  | none => exact Nat.le_add_right 1 _
  | some b =>
    have hs := (Nat.le_add_right _ _).trans (r.lift_degrees.1.trans (Nat.pow_le_pow_left hr _))
    have hb := (ha.2 b rfl).trans (Nat.pow_le_pow_left hr _)
    have he := coset_size (b.project r.onSource) hs
      (by simpa only [GeneratorCoset.project,List.length_map] using hb)
    change (true :: _).length ≤ _
    rw [List.length_cons,Nat.add_comm]
    exact he

theorem top_size (z : GeneratorCoset r.Top) (hz : r.topQuestion.Good (some z))
    (hr : r.measure ≤ N) : 1 + (r.topWire z).length ≤ wires N := by
  have hs := (Nat.le_add_left _ _).trans (r.lift_degrees.1.trans (Nat.pow_le_pow_left hr _))
  have hb := (Short.top_length hz).trans ((Nat.pow_le_pow_left hr _).trans
    (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le (r.min_measure.trans hr))
      (by decide : 4 ≤ 8)))
  exact coset_size (z.project r.onTop) hs
    (by simpa only [GeneratorCoset.project,List.length_map] using hb)

theorem diagonal_size (z : GeneratorCoset r.Top)
    (a : (r.diagonalInput r.computed z).Reply) (ha : (r.diagonalInput r.computed z).Good a)
    (hr : r.measure ≤ N) :
    ((r.diagonalInput r.computed z).encodeReply a).length ≤ N^15 := by
  apply le_trans ((r.diagonalInput r.computed z).toInternal.reply_size a ha)
  rw [show 15 = 3 * 5 from rfl,Nat.pow_mul]
  exact Nat.pow_le_pow_left (r.square_le.trans (Nat.pow_le_pow_left hr _)) _

end GI.Quartic.Large.Whole
