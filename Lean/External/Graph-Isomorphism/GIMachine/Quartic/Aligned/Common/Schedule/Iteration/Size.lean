module

public import GIMachine.Quartic.Aligned.Common.Schedule.Iteration.Loop
public import GIMachine.Quartic.Aligned.Common.Size

@[expose] public section

/-!
# A polynomial bound on every intermediate height table

Only the clipped index appears in the state, and all lists in the
track are compressed. The estimates hold even for formal iteration
indices beyond the fuel bound.
-/

namespace GI.RAM.Quartic.Aligned.Common.Schedule.Iteration.Task

open GI.Height GI.Faithful GI.Tables.Size

variable (x : Task)

theorem fuel_bound : x.fuel ≤ (x.v.n+2)^25 := by
  rw [fuel,multiplier,show 256 = (2:ℕ)^8 from rfl,← Nat.pow_add,show 8+16 = 24 from rfl,
    Nat.pow_succ (x.v.n+2) 24]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_left _ _) 24) (Nat.le_add_right _ _)

theorem index_bound (i : ℕ) : x.index i + 1 ≤ (x.v.n+2)^26 :=
  add (Nat.le_add_left _ _) ((min_le_right _ _).trans (x.enough.trans x.fuel_bound))
    (Nat.one_le_pow _ _ (by omega))

theorem short {j : ℕ} (r : x.Stage j) (i : ℕ) :
    ((r.entry i).gens.map x.v.act).length ≤ (x.v.n+2)^4 := by
  rw [List.length_map]
  have h := (r.entry i).short
  have h := h.trans_eq (congrArg (fun n : ℕ => n ^ 2) x.v.size)
  exact up (Nat.le_add_left _ _) (h.trans (Nat.pow_le_pow_left
    (Nat.le_add_right x.v.n 2) 2)) (by decide)

theorem entry_bound {j : ℕ} (r : x.Stage j) (i : ℕ) :
    ((Codec.permutation x.v.n).list.put ((r.entry i).gens.map x.v.act)).length ≤ (x.v.n+2)^7 :=
  GI.Tables.Size.list _ _ (Nat.le_add_left _ _) (x.short r i) (by decide : 1 ≤ 2)
    (fun _ _ => permutation (Nat.le_succ _) _)

theorem state_bound (i : ℕ) : (x.state i).length ≤ (x.v.n+2)^36 := by
  rw [state,packed,record,List.length_append,Codec.nat_length]
  apply plus (k := 26) (m := 35) (Nat.le_add_left _ _) (x.index_bound i)
  apply fields_bound (t := 26) (b := 7) (Nat.le_add_left _ _)
  · rw [List.length_ofFn]
    exact x.index_bound i
  intro w hw
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
  exact x.entry_bound _ j.val

end GI.RAM.Quartic.Aligned.Common.Schedule.Iteration.Task
