module

public import GIReduce.Bound.Ordinary.Linked.Run
public import GIReduce.Table.Block.Merge

@[expose] public section

/-!
# A complete reduction for independent active fibers

Each pair of row indices issues its own dialogue on the original
ordinary frame. The top table depends on all the returned entries.
Correctness inspects only questions visited on the realized trace.
-/

namespace GI.Faithful.Linked.Input

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (t : Input d m s k n G Q)
    {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}
    (T : Tables.Reduction r d) (H : t.Limits F c r p)
    (call : Fin k → Fin k → Query (fun u : F.Request c => u.val.Reply) (Answer G))
    (f : ∀ u : F.Request c, u.val.Reply)

def gather : Query (fun u : F.Request c => u.val.Reply) (Tables.Cells G k) :=
  (Tables.Collect.fill none (fun z => call z.1 z.2) (Tables.Layer.pairs k)).bind fun grid =>
    .done fun i j => grid (i,j)

omit [Group G] in
theorem gather_at (i j : Fin k) : (gather call).run f i j = (call i j).run f := by
  rw [gather,Query.run_bind,Query.run,Tables.Collect.at_index _ _ _ _ (Tables.Layer.pairs_mem i j)]

omit [Group G] in
theorem entry_requests (i j : Fin k) : (call i j).requests f ⊆ (gather call).requests f := by
  rw [gather,Query.requests_bind,Query.requests,List.append_nil,Tables.Collect.requests]
  exact fun _ hu => List.mem_flatMap.mpr ⟨(i,j),Tables.Layer.pairs_mem i j,hu⟩

def solve := (gather call).bind (t.recover T H)

theorem solve_short : Tables.Compact m ((t.solve T H call).run f) := by
  rw [solve,Query.run_bind]
  exact t.recover_short T H _ f

theorem solve_exact (ht : T.Correct) (hp : T.Priced) (hi : t.S.Independent)
    (hc : ∀ i j, (∀ u ∈ (call i j).requests f, u.val.Good (f u)) →
      values ((call i j).run f) = t.cell i j ∧ Tables.Compact m ((call i j).run f))
    (hf : ∀ u ∈ (t.solve T H call).requests f, u.val.Good (f u)) :
    values ((t.solve T H call).run f) = t.solutions := by
  rw [solve,Query.requests_bind] at hf
  have he (i j : Fin k) :
      values ((gather call).run f i j) = t.cell i j ∧ Tables.Compact m ((gather call).run f i j) := by
    rw [gather_at]
    exact hc i j fun u hu => hf u (List.mem_append_left _ (entry_requests call f i j hu))
  rw [solve,Query.run_bind]
  exact t.recover_exact T H _ f ht hp hi (fun i j => (he i j).1) (fun i j => (he i j).2)
    (fun u hu => hf u (List.mem_append_right _ hu))

theorem solve_priced (hd : 5 ≤ d) (hp : T.Priced) {W L : ℕ}
    (hc : ∀ i j, (call i j).localCost f ≤ W ∧ ((call i j).requests f).length ≤ L) :
    (t.solve T H call).localCost f ≤
      k^2 * W + (Matching.work r p).eval (Scales.mk d).F j.measure ∧
    ((t.solve T H call).requests f).length ≤
      k^2 * L + (Matching.calls r p).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hq⟩ := t.recover_priced T H ((gather call).run f) f hd hp
  rw [solve,Query.localCost_bind,Query.requests_bind,List.length_append]
  refine ⟨Nat.add_le_add ?_ hw,Nat.add_le_add ?_ hq⟩
  · rw [gather,Query.localCost_bind,Query.localCost,Nat.add_zero,Tables.Collect.localCost,
      ← Tables.Layer.pairs_length]
    exact Query.map_sum_le _ _ _ (fun i _ => (hc i.1 i.2).1)
  rw [gather,Query.requests_bind,Query.requests,List.append_nil,Tables.Collect.requests,
    ← Tables.Layer.pairs_length]
  exact Query.flatMap_length_le _ _ _ (fun i _ => (hc i.1 i.2).2)

end GI.Faithful.Linked.Input
