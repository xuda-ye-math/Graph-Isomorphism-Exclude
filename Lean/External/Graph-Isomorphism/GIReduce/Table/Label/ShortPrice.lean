module

public import GIReduce.Table.Label.Scale

@[expose] public section

/-!
# Short clusters on an auxiliary point domain

The packet is measured on the original base. Bound the cluster request
using the square of the common scale as its temporary header bound.
-/

namespace GI.Tables.Label.Point

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d W : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G} (S : Scope R H)
    {M K : Subgroup H} (p : Point M K) (c : Cells H p.size) (a : Fin p.clusters)
    (u : H) (hs : (p.children a).points.length ≤ d)
    (h : Scale R r t W) (hp : p.BoundedBy d W)

include h hp

theorem short_size (z : (p.layer.grid a c u).Assignment) (hc : SmallCells s c) :
    (S.shortRequest r t p.layer a c u hs z).val.measure R ≤ W ^ 26 := by
  have hw' : W ≤ W ^ 2 := Nat.le_self_pow (by decide) _
  have hq := Size.one ((p.layer.count_le a).trans hp.size)
  have hl : z.generators.length ≤ (W ^ 2) ^ 3 := by
    rw [← Nat.pow_mul]
    apply le_trans (z.generators_length (s ^ 2) (fun i => hc _ _ _ (z.matched_eq i)))
    exact Size.up h.two (Size.mul hq (Size.plus h.two h.sq hq)) (by decide)
  have hr : (p.layer.right S.base a u).generators.length ≤ (W ^ 2) ^ 3 := by
    rw [Layer.right, List.length_map, ← Nat.pow_mul]
    exact (Layer.stabilizerList_length S.base a).trans (Size.up h.two
      (Size.mul (Size.one hp.clusters) (Size.mul (Size.one h.two) (S.length.trans h.sq)))
      (by decide))
  let w := p.layer.request S.base a c u hs z
  rw [show 26 = 2 * 13 from rfl, Nat.pow_mul]
  apply S.rebase_size w.overBase (h.lower.trans hw')
  · exact h.degree.trans hw'
  · exact Size.add h.two hq (Size.one h.one)
  · exact (t.gens_le R).trans (h.packet.trans hw')
  · simpa only [w, WreathRequest.overBase, Layer.request, GI.Tables.Grid.Assignment.coset,
      GeneratorCoset.project, List.length_map] using hl
  · simpa only [w, WreathRequest.overBase, Layer.request, GeneratorCoset.project,
      List.length_map] using hr

theorem reserve_bound : p.layer.reserve (s := s) a ≤ W ^ 7 := by
  have hq := Size.one ((p.layer.count_le a).trans hp.size)
  have he := Size.plus h.two hq (Size.mul hq (Size.one ((Nat.le_succ _).trans h.degree)))
  have hs := Nat.pow_le_pow_left he 2
  rw [← Nat.pow_mul] at hs
  exact Size.plus h.two hs (Size.one h.one)

theorem prepare_bound : S.shortUnits p.layer a * t.measure R ^ r.operation ≤ W ^ 7 := by
  have hq := (p.layer.count_le a).trans hp.size
  have ha := Size.mul (Size.one hp.clusters) (Size.mul (Size.one h.two) (S.length.trans h.sq))
  have he := Size.plus h.two (Size.plus h.two ha (Nat.pow_le_pow_left hq 2)) (Size.one h.one)
  exact Size.mul he (Size.one h.operation)

variable (f : Replies R r t)

theorem send_within (z : (p.layer.grid a c u).Assignment) (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (S.shortSend r t p.layer a c u hs z)
      ⟨W ^ 28, 1, W ^ 26⟩ := by
  have he := p.short_size S c a u hs h hp z hc
  refine ⟨?_,le_rfl,?_⟩
  · rw [Scope.shortSend, Query.localCost, Query.localCost, Query.localCost, Nat.add_zero]
    exact Size.mul (Size.plus h.two he (p.reserve_bound a h hp)) (Size.one h.operation)
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact he

theorem short_within (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (S.short r t p.layer a c u hs)
      ⟨W ^ 29, 1, W ^ 26⟩ := by
  have hw := Size.plus h.two (p.prepare_bound S a h hp) (le_refl (W ^ 28))
  apply Charges.raise _ hw le_rfl le_rfl
  apply Charges.charge
  split
  · exact Charges.done _
  · exact p.send_within S c a u hs h hp f _ hc

end GI.Tables.Label.Point
