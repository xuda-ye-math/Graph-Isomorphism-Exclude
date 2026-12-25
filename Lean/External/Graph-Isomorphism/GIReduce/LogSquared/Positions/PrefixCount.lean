module

public import GIReduce.LogSquared.Positions.PrefixSolve

@[expose] public section

/-!
# No recursive multiplier for the saved suffix tables
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

namespace Prefix
variable {G I Q K : Type} [Group G] [Group K] [Group Q]
    (A : Named G I) (f : G →* Q)

variable (P : Check A K)

open GI.Tables.Subset Coupling

variable (D : Data A K) (N : ℕ) (hd : Correct A f P D N)
    (service : ∀ p : Pair (G × K), p.Reply)

variable {n : ℕ} {c : Cache A K}
  (hs : 0 < n → Good A f P D N (n-1) c)
  {x : A.Frame} (hx : A.length x + n ≤ N)

variable [DecidableEq A.Frame] [DecidableEq G]

variable {b t : ℕ} (hb : Bounds A D N b t)

omit [DecidableEq A.Frame] [DecidableEq G] [Group K] in
include hb in
theorem keys_count (n : ℕ) : (keys A D N n).length ≤ D.frames.length*b := by
  unfold keys
  refine (Query.flatMap_length_le _ _ b ?_).trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _))
  intro x hx
  rw [List.length_map]
  have he := of_decide_eq_true (List.mem_filter.mp hx).2
  exact hb.reps x (by omega) none

def budget (b t : ℕ) := D.frames.length*b*(D.indices.length*(b*t+1))

include hd hb in
theorem layer_count (n : ℕ) (c : Cache A K) :
    ((layer A D N n c).requests service).length ≤ budget A D b t := by
  rw [layer,Query.requests_bind,Query.requests,List.append_nil]
  refine (Query.visit_count _ _ _ (n := D.indices.length*(b*t+1)) ?_).trans
    (Nat.mul_le_mul_right _ (keys_count A D N hb n))
  rintro ⟨x,w⟩ hx
  have h := ((keys_iff A f P D N hd n x w).mp hx).1
  rw [save,Query.requests_bind,Query.requests,List.append_nil]
  exact cell_count A D N service h hb c w

include hd hb in
theorem build_count (d : ℕ) :
    ((build A D N d).requests service).length ≤ (d+1)*budget A D b t := by
  induction d with
  | zero =>
    rw [build,zero_add,one_mul]
    exact layer_count A f P D N hd service hb 0 _
  | succ d ih =>
    rw [build,Query.requests_bind,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add ih (layer_count A f P D N hd service hb _ _)

include hd hb in
theorem solve_count :
    ((solve A D N).requests service).length ≤ (N+1)*budget A D b t := by
  rw [solve,Query.requests_bind,Query.requests,List.append_nil]
  exact build_count A f P D N hd service hb N

end Prefix

end Mixed
end GI.LogSquared.Positions
end

