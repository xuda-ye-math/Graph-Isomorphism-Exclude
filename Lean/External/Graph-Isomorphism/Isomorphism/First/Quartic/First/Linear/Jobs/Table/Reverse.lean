module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Scan

@[expose] public section

/-!
# The order of the conjunction inside one listed branch

The mathematical routine solves the tail before meeting the head.
Consequently the first physical operation reads the final input cell.
The prefix of the iteration corresponds to a suffix of the input list.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Session

open GI.Tables GI.RAM GI.RAM.Formula
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable (x : Session) (hd : 1 ≤ x.d) (c : List x.Value)

abbrev conjunction := Listed.conjunction x.R x.r x.t hd c

abbrev suffix (k : ℕ) := x.conjunction hd (c.drop (c.length-k))
abbrev index (j : Fin c.length) : Fin c.length := ⟨c.length-(j.val+1),by omega⟩
abbrev operand (j : Fin c.length) := c.get (x.index c j)

abbrev turn (j : Fin c.length) :=
  x.meet hd (x.operand c j) ((x.suffix hd c j.val).run x.f)

theorem suffix_zero :
    x.suffix hd c 0 = .charge (x.t.measure x.R * x.t.measure x.R ^ x.r.operation)
      (.done (Orbit.start x.R)) := by
  rw [suffix,Nat.sub_zero,List.drop_length]
  rfl

theorem suffix_full : x.suffix hd c c.length = x.conjunction hd c := by
  rw [suffix,Nat.sub_self,List.drop_zero]

theorem suffix_step (j : Fin c.length) :
    x.suffix hd c (j.val+1) = (x.suffix hd c j.val).bind (x.meet hd (x.operand c j)) := by
  have len : c.length-(j.val+1) < c.length := by omega
  rw [suffix,List.drop_eq_getElem_cons len,conjunction,Listed.conjunction]
  rw [show c.length-(j.val+1)+1 = c.length-j.val by omega]
  rfl

theorem suffix_value (j : Fin c.length) :
    x.result (x.turn hd c j) = x.result (x.suffix hd c (j.val+1)) := by
  rw [result,result,x.suffix_step,Query.run_bind]

theorem suffix_requests (k : ℕ) (hk : k ≤ c.length) :
    (x.suffix hd c k).requests x.f = ((List.finRange c.length).take k).flatMap
      (fun j => (x.turn hd c j).requests x.f) := by
  induction k with
  | zero => rw [x.suffix_zero,List.take_zero]; rfl
  | succ k ih =>
    let j : Fin c.length := ⟨k,hk⟩
    have lt : k < (List.finRange c.length).length := by simpa using hk
    rw [x.suffix_step hd c j, Query.requests_bind, List.take_succ_eq_append_getElem lt,
      List.flatMap_append,List.flatMap_singleton,ih (by omega),List.getElem_finRange]
    rfl

theorem conjunction_requests :
    (x.conjunction hd c).requests x.f = (List.finRange c.length).flatMap
      (fun j => (x.turn hd c j).requests x.f) := by
  have h := x.suffix_requests hd c c.length le_rfl
  rw [x.suffix_full,List.take_of_length_le (by simp)] at h
  exact h

theorem turn_used (j : Fin c.length) (w : x.Request) (hw : x.used (x.turn hd c j) w) :
    x.used (x.conjunction hd c) w := by
  rw [used,x.conjunction_requests]
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,hw⟩

end GI.Quartic.TableRAM.Session

