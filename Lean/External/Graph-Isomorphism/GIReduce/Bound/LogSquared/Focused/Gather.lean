module

public import GIReduce.Bound.LogSquared.Focused.Recover

@[expose] public section

/-!
# Independent cells on the same limited channel

The final projection uses a single table. The entries are computed
exactly once for each ordered pair, including diagonal pairs.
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

namespace Gather
open GI.Faithful.Linked.Input
variable (D : MovingRows.Fit t.numbered a B) (hw : t.width ≤ W)
    (call : Fin k → Fin k → Dialogue F c w u (Answer G)) (fee : ℕ) (f : Inputs F c w u)

def grid : Dialogue F c w u (Tables.Cells G k) :=
  (Tables.Collect.fill none (fun ij => call ij.1 ij.2) (Tables.Layer.pairs k)).bind fun y =>
    .done fun i v => y (i,v)

def solve : Dialogue F c w u (Answer G) :=
  (grid call).bind fun M => Recover.send P H hn D hw M fee

theorem short : Tables.Compact m ((solve P H hn D hw call fee).run f) := by
  rw [solve,Query.run_bind]
  exact Recover.short P H hn D hw _ fee f

theorem correct (hi : t.S.Independent)
    (hc : ∀ i v, Checks f (call i v) → values ((call i v).run f) = t.cell i v ∧
      Tables.Compact m ((call i v).run f))
    (ok : Checks f (solve P H hn D hw call fee)) :
    values ((solve P H hn D hw call fee).run f) = t.solutions := by
  rw [Checks,solve,Query.requests_bind] at ok
  have he (i v : Fin k) :
      values ((grid call).run f i v) = t.cell i v ∧ Tables.Compact m ((grid call).run f i v) := by
    rw [grid,Query.run_bind,Query.run,Tables.Collect.at_index _ _ _ _ (Tables.Layer.pairs_mem i v)]
    apply hc i v
    intro z hz
    apply ok z
    apply List.mem_append_left
    rw [grid,Query.requests_bind,Query.requests,List.append_nil,Tables.Collect.requests]
    exact List.mem_flatMap.mpr ⟨(i,v),Tables.Layer.pairs_mem i v,hz⟩
  rw [solve,Query.run_bind]
  exact Recover.correct P H hn D hw _ fee f hi (fun i v => (he i v).1) (fun i v => (he i v).2)
    (fun z hz => ok z (List.mem_append_right _ hz))

theorem priced {p q : ℕ} (hc : ∀ i v, (call i v).localCost f ≤ p ∧
    ((call i v).requests f).length ≤ q) :
    let L := solve P H hn D hw call fee
    L.localCost f ≤ k^2*p+(fee+work) ∧ (L.requests f).length ≤ k^2*q+calls := by
  have hp := Recover.priced P H hn D hw ((grid call).run f) fee f
  constructor
  · rw [solve,Query.localCost_bind]
    apply Nat.add_le_add _ hp.1
    rw [grid,Query.localCost_bind,Query.localCost,Nat.add_zero,Tables.Collect.localCost,
      ← Tables.Layer.pairs_length]
    exact Query.map_sum_le _ _ _ (fun i _ => (hc i.1 i.2).1)
  rw [solve,Query.requests_bind,List.length_append]
  apply Nat.add_le_add _ hp.2
  rw [grid,Query.requests_bind,Query.requests,List.append_nil,Tables.Collect.requests,
    ← Tables.Layer.pairs_length]
  exact Query.flatMap_length_le _ _ _ (fun i _ => (hc i.1 i.2).2)

end Gather
end GI.LogSquared.Wide.Focused
end
