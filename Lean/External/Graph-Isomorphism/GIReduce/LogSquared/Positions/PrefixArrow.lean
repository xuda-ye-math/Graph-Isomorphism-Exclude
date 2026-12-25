module

public import GIReduce.LogSquared.Positions.PrefixLookup

@[expose] public section

/-!
# Intersecting all extensions at a position with its single local arrow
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

def arrow (n : ℕ) (c : Cache A K) (x : A.Frame) (i : I) (u : G) :=
  Coupling.combine (atom A D x (some i) u)
    (if 0 < n then (D.letters i).map fun v => readAt A D c (push A x i v) u else [])

theorem arrow_count (n : ℕ) (c : Cache A K) (x : A.Frame) (i : I) (u : G) :
    ((arrow A D n c x i u).requests service).length ≤ (D.letters i).length := by
  refine (combine_count _ _ _).trans ?_
  split <;> simp

include hd hs hx in
theorem arrow_iff (i : I) {u : G} (hu : u ∈ D.reps x (some i)) (g : G × K) :
    g ∈ answers ((arrow A D n c x i u).run service) ↔
      u⁻¹*g.1 ∈ testRow A f x (some i) ∧ Pack A P n x i g := by
  rw [arrow,combine_iff,atom_iff A f P D N hd (by omega) _ hu,Pack,and_assoc]
  apply and_congr_right
  intro hg
  apply and_congr_right'
  split
  next hn =>
    rw [List.forall_mem_map]
    have he (v : Letter A i) := read_iff A f P D N hd (hs hn) (push A x i v)
      (by rw [push_length]; omega) u g (lock_push A f x i v hg)
    exact ⟨fun h _ v => (he v).mp (h v (hd.letters i v)),
      fun h v _ => (he v).mpr (h hn v)⟩
  next hn => simp [hn]

end Prefix

end Mixed
end GI.LogSquared.Positions
end

