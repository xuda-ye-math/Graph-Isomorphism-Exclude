module

public import GIMachine.Window.Decode

@[expose] public section

/-!
# Accounting for both local packets

The degree and generator list can be arbitrary. In particular, the
request estimate does not assume that the generators were shortened.
The input and output charges are both included in the standalone price.
-/

namespace GI.RAM.Window

open GI.Faithful GI.Faithful.Window

variable (q : Task)

theorem request_cost : q.encode.length ≤ charge q := by
  have hl := (Codec.permutation q.n).list_length_le q.gens ((q.n+1)^2)
    (fun p _ => table_length p)
  have hr := table_length q.shift
  change (Codec.nat.put q.n ++ ((Codec.permutation q.n).list.put q.gens ++
    (Codec.permutation q.n).put q.shift) ++ List.ofFn q.mark).length ≤ _
  simp only [List.length_append,Codec.nat_length,List.length_ofFn]
  apply le_trans _ (Nat.le_add_right q.setup _)
  unfold Task.setup
  ring_nf at hl hr ⊢
  omega

theorem response_cost {r : q.Reply} (hv : q.Valid r) :
    (q.respond r).length ≤ (charge q)^120 := by
  have hlo : q.n + 1 ≤ (q.n+1)^6 := Nat.le_self_pow (by decide) _
  have hu := lower_setup q
  have hs : q.size ≤ charge q := by unfold Task.size; omega
  exact (q.response_size hv).trans ((Nat.pow_le_pow_left hs _).trans
    (Nat.pow_le_pow_right (by have := lower_count q; omega) (by decide)))

theorem preparation_cost :
    100000 * (q.n+1)^5 * (q.gens.length+1) ≤ 100000 * (charge q)^120 := by
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have h := Nat.mul_le_mul (lower_power q) (lower_count q)
  rw [← sq] at h
  exact h.trans (Nat.pow_le_pow_right (by have := lower_count q; omega) (by decide))

theorem account (a : ℕ) :
    1 + 100000 * (q.n+1)^5 * (q.gens.length+1) + (a + 1201) * (charge q)^120 ≤
      (a + 101202) * (charge q)^120 := by
  have hl := preparation_cost q
  have hh := (lower_count q).trans (lower_cost q)
  rw [Nat.add_mul, Nat.add_mul]
  omega

theorem include_io (a : ℕ) {r : q.Reply} (hv : q.Valid r) :
    q.encode.length + (a + 101202) * (charge q)^120 + (q.respond r).length ≤
      (a + 101204) * (charge q)^120 := by
  have hx := (request_cost q).trans (lower_cost q)
  have hy := response_cost q hv
  rw [Nat.add_mul,Nat.add_mul]
  omega

end GI.RAM.Window
