module

public import GIReduce.Bound.LogSquared.Focused.Turn

@[expose] public section

/-!
# A bounded walk in one root stabilizer

The initial list has the weaker screen bound. Every subsequent
answer has the stronger compactness guarantee.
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

def walk : ℕ → Dialogue F c w u (Answer (t.S.isotropy i))
  | 0 => .charge fee (.done (some (t.start i)))
  | v+1 => (walk v).bind (D.turn i b v fee)

theorem walk_short (hu : r ≠ 0) :
    Tables.Compact m ((D.walk i b fee r).run f) := by
  cases r with
  | zero => exact (hu rfl).elim
  | succ v =>
    rw [walk, Query.run_bind]
    exact D.turn_short i b v fee f _

theorem walk_width (z : GeneratorCoset (t.S.isotropy i))
    (h : (D.walk i b fee r).run f = some z) : z.generators.length ≤ t.width^3 := by
  by_cases hu : r = 0
  · subst r
    rw [walk, Query.run, Query.run, Option.some.injEq] at h
    subst z
    exact t.subgroupGens_length i
  exact t.short_width i z (D.walk_short i b r fee f hu) h

theorem walk_exact
    (hf : Checks f (D.walk i b fee r)) :
    values ((D.walk i b fee r).run f) = A.rooted t.S i r t.source b := by
  induction r with
  | zero => exact t.start_exact A i b
  | succ v ih =>
    rw [Checks, walk, Query.requests_bind] at hf
    rw [walk, Query.run_bind]
    exact D.turn_exact i b v fee f _ (D.walk_width i b v fee f)
      (ih (fun _ h => hf _ (List.mem_append_left _ h)))
      (fun _ h => hf _ (List.mem_append_right _ h))


theorem walk_price :
    let L := D.walk i b fee r
    L.localCost f ≤ (r+1)*stepWork W fee work ∧
      (L.requests f).length ≤ r*stepCalls W calls := by
  induction r with
  | zero =>
    simp only [walk,Query.localCost,Query.requests,List.length_nil,Nat.add_zero,
      zero_add,one_mul,zero_mul]
    exact ⟨Nat.le_add_right _ _,le_rfl⟩
  | succ v ih =>
    obtain ⟨hw,hc⟩ := D.turn_price i b v fee f ((D.walk i b fee v).run f)
    dsimp only
    rw [walk,Query.localCost_bind,Query.requests_bind,List.length_append,Nat.succ_mul,
      Nat.succ_mul v (stepCalls W calls)]
    exact ⟨Nat.add_le_add ih.1 hw,Nat.add_le_add ih.2 hc⟩

end Route
end GI.LogSquared.Wide.Focused
end
