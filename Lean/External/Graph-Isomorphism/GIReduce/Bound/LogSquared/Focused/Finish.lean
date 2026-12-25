module

public import GIReduce.Bound.LogSquared.Focused.Branch

@[expose] public section

/-!
# The final table of connected components

No local letters remain in this last table. An empty local action
is enough because the original top acts faithfully on its own domain.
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

def original (t : Linked.Input d m s k n G Q) (a : ℕ) : MovingRows.Fit t.numbered a Q where
  split := {
    b := s
    t := 0
    top := t.numbered.action
    localAction := 1
    joint := fun _ _ h => t.numbered.injective (congrArg Prod.fst h)
    top_le := le_rfl
    local_le := Nat.zero_le _ }
  small := Nat.zero_le _
  bound := MovingRows.image_bound t.numbered (MonoidHom.id _)

omit [DecidableEq G] in
include D in
theorem bundled : (t.bundle A).width ≤ W :=
  (Nat.le_self_pow (by decide : 3 ≠ 0) t.width).trans D.width

def grid := Gather.grid (fun i => D.branch i fee)

def solve : Dialogue F c w u (Answer G) :=
  (D.grid fee).bind fun M =>
    .charge fee (Recover.send D.tables D.space D.packets (original (t.bundle A) a)
      D.bundled (t.assembled A M) fee)

theorem grid_exact (ok : Checks f (D.grid fee)) :
    t.ExactBranches A ((D.grid fee).run f) := by
  intro i v
  rw [grid,Gather.grid,Query.run_bind,Query.run,Tables.Collect.at_index _ _ _ _
    (Tables.Layer.pairs_mem i v)]
  apply D.branch_exact
  intro z hz
  apply ok z
  rw [grid,Gather.grid,Query.requests_bind,Query.requests,List.append_nil,Tables.Collect.requests]
  exact List.mem_flatMap.mpr ⟨(i,v),Tables.Layer.pairs_mem i v,hz⟩

theorem solve_exact (ok : Checks f (D.solve fee)) :
    values ((D.solve fee).run f) = t.solutions := by
  rw [Checks,solve,Query.requests_bind,Query.requests] at ok
  rw [solve,Query.run_bind,Query.run,← t.bundle_exact A]
  have he := D.grid_exact fee f (fun z hz => ok z (List.mem_append_left _ hz))
  exact Recover.correct D.tables D.space D.packets (original (t.bundle A) a)
    D.bundled _ fee f D.link.grouped_independent (t.assembled_exact _ _ he) (t.assembled_short A _)
    (fun z hz => ok z (List.mem_append_right _ hz))

theorem solve_short : Tables.Compact m ((D.solve fee).run f) := by
  rw [solve,Query.run_bind,Query.run]
  exact Recover.short D.tables D.space D.packets (original (t.bundle A) a) D.bundled _ fee f

end Route
end GI.LogSquared.Wide.Focused
end
