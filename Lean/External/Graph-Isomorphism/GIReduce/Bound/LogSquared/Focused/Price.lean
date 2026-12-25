module

public import GIReduce.Bound.LogSquared.Focused.Finish

@[expose] public section

/-!
# Count at the original input size

The square counts root images, the remaining factor of k counts
radii. Local charges are independent of the request count.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Focused
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Linked
variable {G Q B : Type} [Group G] [Group Q] {s m n k a l W work calls fee : ℕ}
    {R : Numbered d s G} {t : Linked.Input d m s k n G Q}

open GI.Faithful.Linked.Input
namespace Route
variable {A : Parts t.S.rows (Fin l)}
    (D : Route t A F c w u N a W work calls) [DecidableEq G]
    (i : Fin k) (b : Fin n → Bool) (r : ℕ) (fee : ℕ)
    (f : Inputs F c w u)

def effort (k W fee work : ℕ) :=
  k^2*(fee+(k+1)*stepWork W fee work)+(fee+(fee+work))

def count (k W calls : ℕ) := (k^3*(W^2+1)+1)*calls

theorem grid_price :
    ((D.grid fee).localCost f ≤ k^2*(fee+(k+1)*stepWork W fee work)) ∧
    ((D.grid fee).requests f).length ≤ k^2*(k*stepCalls W calls) := by
  constructor
  · rw [grid,Gather.grid,Query.localCost_bind,Query.localCost,Nat.add_zero,
      Tables.Collect.localCost,← Tables.Layer.pairs_length]
    exact Query.map_sum_le _ _ _ (fun x _ => (D.branch_price x.1 fee f x.2).1)
  rw [grid,Gather.grid,Query.requests_bind,Query.requests,List.append_nil,
    Tables.Collect.requests,← Tables.Layer.pairs_length]
  exact Query.flatMap_length_le _ _ _ (fun x _ => (D.branch_price x.1 fee f x.2).2)

theorem solve_price :
    (D.solve fee).localCost f ≤ effort k W fee work ∧
    ((D.solve fee).requests f).length ≤ count k W calls := by
  have hg := D.grid_price fee f
  have hr := Recover.priced D.tables D.space D.packets (original (t.bundle A) a) D.bundled
    (t.assembled A ((D.grid fee).run f)) fee f
  rw [solve,Query.localCost_bind,Query.localCost,Query.requests_bind,
    Query.requests,List.length_append]
  refine ⟨Nat.add_le_add hg.1 (Nat.add_le_add_left hr.1 _),?_⟩
  rw [count,Nat.succ_mul,pow_succ k 2,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.add_le_add hg.2 hr.2

theorem uniform {K : ℕ} (hk : k ≤ K) :
    (D.solve fee).localCost f ≤ effort K W fee work ∧
    ((D.solve fee).requests f).length ≤ count K W calls := by
  obtain ⟨hw,hc⟩ := D.solve_price fee f
  exact ⟨hw.trans (Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_left hk _)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ hk)) _)) _),
    hc.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)) _))⟩

end Route
end GI.LogSquared.Wide.Focused
end
