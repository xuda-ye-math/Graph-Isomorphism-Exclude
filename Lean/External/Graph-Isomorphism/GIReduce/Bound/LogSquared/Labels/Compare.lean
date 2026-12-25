module

public import GIReduce.Bound.LogSquared.Labels.Relay
public import GIReduce.Table.Fixed.Joint.Run

@[expose] public section

/-!
# Joint label comparison on a split root

Use only the inner comparison from the label algorithm. The projection
back to the acting group is unchanged. Each internal question consumes
exactly one packet on the original channel.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Labels
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)

open GI.Tables.Fixed GI.Tables.Fixed.Joint
variable {S} (h : Margin S F c w u N) {H P : Type} [Group H] [Group P]
    {k : ℕ} {E : Extension d H P} {τ : RightAction H (Fin k)} {i : Fin k}
    (D : Scope R H) (r : Rates) (hd : 1 ≤ d) (z : Labelling E τ i)
    (hz : z.extra.degree ≤ allowance d N) (a : Cells H k) (fee : ℕ) (f : Inputs F c w u)

def compare : Dialogue F c w u (Answer H) :=
  .charge fee ((lift h z.extra hz r z.localInput fee (z.inner D r hd a)).bind
    fun b => .done ((z.projection D).descend b))

theorem correct (ht : ∀ j, ∃ g, τ.act i g = j) (hc : Compatible τ (entries a))
    (ok : Checks f (compare h D r hd z hz a fee)) :
    Exact ((compare h D r hd z hz a fee).run f) (Matches τ (entries a)) := by
  rw [Checks,compare,Query.requests,Query.requests_bind,Query.requests,List.append_nil] at ok
  rw [compare,Query.run,Query.run_bind,Query.run,
    run h z.extra hz r z.localInput fee f (z.inner D r hd a)]
  apply (z.projection D).descend_exact τ a
  exact (E.restriction z.labels).solve_exact (z.scope D) (Joint.internal r) z.localInput hd
    _ _ ((z.projection D).transitive τ i ht) ((z.projection D).compatible τ a hc)
    (checked h z.extra hz r z.localInput fee f (z.inner D r hd a) ok)

theorem priced {W : ℕ} (hw : z.basis D r ≤ W) :
    let q := compare h D r hd z hz a fee
    q.localCost f ≤ fee + (W^43 + W^41*fee) ∧ (q.requests f).length ≤ W^41 := by
  let g := replies h z.extra hz r z.localInput fee f
  have he := (E.restriction z.labels).solve_within (z.scope D) (Joint.internal r)
    z.localInput hd _ g hw ((z.projection D).compact a)
  have ht := trace h z.extra hz r z.localInput fee f (z.inner D r hd a)
  simp only [compare,Query.localCost,Query.localCost_bind,Query.requests,Query.requests_bind,
    List.append_nil,add_zero,ht.1,ht.2]
  exact ⟨Nat.add_le_add_left (Nat.add_le_add he.1 (Nat.mul_le_mul_right _ he.2.1)) _,he.2.1⟩

end GI.LogSquared.Wide.Labels
end
