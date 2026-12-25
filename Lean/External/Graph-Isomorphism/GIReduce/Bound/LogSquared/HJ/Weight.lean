module

public import GIReduce.Bound.LogSquared.HJ.Query
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Size of the machine values

The group field carries one extra identity, also for degree zero.
-/

namespace GI.Faithful.Window.HJ
open Cited Lang

theorem group_weight {n : ℕ} (s : List (Perm n)) (hs : s.length ≤ n^2) :
    (encGroup s).wt ≤ 2 * ((n + 2) + (2 * ((n^2 + 1) * (4 * (n+1)^2)) + (n^2+1) + 4)) + 6 := by
  let l := (1 :: s).map encPerm
  have hl : l.length ≤ n^2+1 := by simp [l, hs]
  have sum : (l.map Val.wt).sum ≤ (n^2+1) * (4 * (n+1)^2) := by
    have h := List.sum_le_length_nsmul (l.map Val.wt) (4 * (n+1)^2) (by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hv
      exact wt_encPerm_le g)
    rw [List.length_map, smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ hl)
  have := wt_list_le l
  exact (wt_list2_le (.nat n) (.list l)).trans (by have := wt_nat_le n; omega)

variable {q : Task} {s : List (Perm q.n)}

theorem state_weight (hs : Prepared q s) :
    (state q.n s (src q) (tgt q)).wt + 1 ≤ 100 * (q.n+2)^4 := by
  have hx := wt_encFun_le (src q) (B := 1) fun i => by
    unfold src
    cases q.mark i <;> decide
  have hy := wt_encFun_le (tgt q) (B := 1) fun i => by
    unfold tgt src
    cases q.mark (q.shift i) <;> decide
  have hz := wt_encFun_le (fun _ : Fin q.n => 1) (B := 1) (fun _ => le_rfl)
  have hg := group_weight s hs.short
  have hn := wt_nat_le q.n
  have hb := wt_boolVal_le false
  have ht := wt_nat_le 2
  have h := wt_list_le [.nat q.n, encGroup s, encFun fun _ : Fin q.n => 1,
    encFun (src q), encFun (tgt q), .list [], .list [], boolVal false, .nat 2, .nat q.n]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, wt_list_nil] at h
  unfold state
  linarith [Nat.zero_le q.n, Nat.zero_le (q.n^2), Nat.zero_le (q.n^3), Nat.zero_le (q.n^4)]

theorem request_weight (hs : Prepared q s) : (request q s).wt ≤ 210 * (q.n+2)^4 := by
  have h := state_weight hs
  have hr : rank q.n ≤ q.n+6 := by unfold rank; omega
  unfold request
  refine (wt_list2_le _ _).trans ?_
  linarith [wt_nat_le (rank q.n), Nat.zero_le q.n, Nat.zero_le (q.n^2),
    Nat.zero_le (q.n^3), Nat.zero_le (q.n^4)]

end GI.Faithful.Window.HJ
