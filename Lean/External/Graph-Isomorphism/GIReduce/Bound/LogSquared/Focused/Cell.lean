module

public import GIReduce.Bound.LogSquared.Focused.Probe

@[expose] public section

/-!
# All target labels for one prescribed row image

The short answer bound holds on arbitrary replies. Only the
reconstruction of the intended coset uses valid replies.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Focused
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Linked
variable {G Q B : Type} [Group G] [Group Q] {s m n k a l W work calls fee : ℕ}
    {R : Numbered d s G} {t : Linked.Input d m s k n G Q}

variable (P : TablesAt F c w u N work calls)
    (H : Capacity F c w u N a B)
    (hn : W^42 ≤ N)

namespace Marked
open GI.Faithful.Linked.Input
variable (D : t.Marked l a B) (hw : t.width ≤ W) (hl : k*(l+1) ≤ W)
    [DecidableEq G] (i v : Fin k) (fee : ℕ) (f : Inputs F c w u)

def branch (q : Fin l) := Probe.send P H hn (D.probe i) (D.mark.width hw hl)
  (finProdFinEquiv (v,q)) fee

def branches := Tables.Collect.fill none (branch P H hn D hw hl i v fee) (List.finRange l)

def cell : Dialogue F c w u (Answer G) :=
  .charge fee ((branches P H hn D hw hl i v fee).bind (fun y => .done (Mark.combine t y)))

theorem short : Tables.Compact m ((cell P H hn D hw hl i v fee).run f) := by
  rw [cell,Query.run,Query.run_bind,Query.run]
  exact Tables.shrink_compact _ _

theorem correct (ok : Checks f (cell P H hn D hw hl i v fee)) :
    values ((cell P H hn D hw hl i v fee).run f) = t.cell i v := by
  rw [Checks,cell,Query.requests,Query.requests_bind,Query.requests,List.append_nil,
    branches,Tables.Collect.requests] at ok
  rw [cell,Query.run,Query.run_bind,Query.run]
  apply D.mark.combine_exact i v
  intro q
  rw [branches,Tables.Collect.at_index _ _ _ _ (List.mem_finRange q)]
  exact Probe.correct P H hn (D.probe i) (D.mark.width hw hl) _ fee f (fun z hz =>
    ok z (List.mem_flatMap.mpr ⟨q,List.mem_finRange _,hz⟩))

theorem priced :
    let L := cell P H hn D hw hl i v fee
    L.localCost f ≤ fee+l*(fee+work) ∧ (L.requests f).length ≤ l*calls := by
  have h (q : Fin l) := Probe.priced P H hn (D.probe i) (D.mark.width hw hl)
    (finProdFinEquiv (v,q)) fee f
  constructor
  · rw [cell,Query.localCost,Query.localCost_bind,Query.localCost,Nat.add_zero,
      branches,Tables.Collect.localCost]
    apply Nat.add_le_add_left
    conv_rhs => rw [← List.length_finRange (n := l)]
    exact Query.map_sum_le _ _ _ (fun q _ => (h q).1)
  rw [cell,Query.requests,Query.requests_bind,Query.requests,List.append_nil,
    branches,Tables.Collect.requests]
  conv_rhs => rw [← List.length_finRange (n := l)]
  exact Query.flatMap_length_le _ _ _ (fun q _ => (h q).2)

end Marked
end GI.LogSquared.Wide.Focused
end
