module

public import GIReduce.Table.Fixed.Merge.Short

@[expose] public section

/-!
# Pricing short merges with enlarged row sets

A lifted table may have as many as N^4 rows. Use N^5 as the temporary
header bound, paying for the original base generators once and each
of the two lists before applying the wreath encoding estimate.
-/

namespace GI.Tables.Fixed.Scope

open GI.Faithful

variable {G H : Type} [Group G] [Group H] {s d n m : ℕ}
    {R : Numbered d s G} (S : Scope R H) (r : Rates) (t : Tables.Input G)
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    (p : Layer ρ σ) (a : Fin m) (c : Cells H n) (u : H)
    (hd : (p.children a).points.length ≤ d) (z : (p.grid a c u).Assignment)
    (hn : n ≤ t.measure R ^ 4)

include hn

theorem shortSize (hc : SmallCells s c) :
    (S.shortRequest r t p a c u hd z).val.measure R ≤ t.measure R ^ 65 := by
  let N := t.measure R
  let q := (p.children a).points.length
  have ht : s + t.rows + 2 ≤ N := t.header R
  have hm : 16 ≤ N := t.min_measure R
  have h : 2 ≤ N := by omega
  have he : N ≤ N ^ 5 := Nat.le_self_pow (by decide) _
  have hs := Nat.pow_le_pow_left (show s ≤ N by omega) 2
  have hq : q ≤ N ^ 4 := (p.count_le a).trans hn
  have ha : m ≤ N ^ 4 := p.parent_count.trans hn
  have hl : z.generators.length ≤ (N ^ 5) ^ 3 := by
    rw [← Nat.pow_mul]
    apply le_trans (z.generators_length (s ^ 2) (fun i => hc _ _ _ (z.matched_eq i)))
    exact Size.up h (Size.mul hq (Size.plus h hs hq)) (by decide)
  have hr : (p.right S.base a u).generators.length ≤ (N ^ 5) ^ 3 := by
    rw [Layer.right, List.length_map, ← Nat.pow_mul]
    exact (Layer.stabilizerList_length S.base a).trans
      (Size.up h (Size.mul ha (Size.mul (Size.one h) (S.length.trans hs))) (by decide))
  let w := p.request S.base a c u hd z
  rw [show 65 = 5 * 13 from rfl, Nat.pow_mul]
  apply S.rebase_size w.overBase (hm.trans he)
  · exact (show s + 1 ≤ N by omega).trans he
  · exact Size.plus h hq (Size.one (show 1 ≤ N by omega))
  · exact (t.gens_le R).trans he
  · simpa only [w, WreathRequest.overBase, Layer.request, Grid.Assignment.coset,
      GeneratorCoset.project, List.length_map] using hl
  · simpa only [w, WreathRequest.overBase, Layer.request, GeneratorCoset.project,
      List.length_map] using hr

theorem shortUnits_le : S.shortUnits p a ≤ t.measure R ^ 10 := by
  have ht := t.header R
  have hm := t.min_measure R
  have h : 2 ≤ t.measure R := by omega
  have hs := S.length.trans (Nat.pow_le_pow_left (show s ≤ t.measure R by omega) 2)
  have ha := p.parent_count.trans hn
  have hq := Nat.pow_le_pow_left ((p.count_le a).trans hn) 2
  rw [← Nat.pow_mul] at hq
  exact Size.plus h (Size.plus h (Size.mul ha (Size.mul (Size.one h) hs)) hq)
    (Size.one (show 1 ≤ t.measure R by omega))

theorem shortReserve_le : p.reserve (s := s) a ≤ t.measure R ^ 13 := by
  have ht := t.header R
  have hm := t.min_measure R
  have h : 2 ≤ t.measure R := by omega
  have hq := (p.count_le a).trans hn
  have he := Nat.pow_le_pow_left (Size.plus h hq
    (Size.mul hq (Size.one (show s ≤ t.measure R by omega)))) 2
  rw [← Nat.pow_mul] at he
  exact Size.plus h he (Size.one (show 1 ≤ t.measure R by omega))

variable (f : Replies R r t)

theorem shortSend_within (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (S.shortSend r t p a c u hd z)
      ⟨t.measure R ^ (66 + r.operation), 1, t.measure R ^ 65⟩ := by
  have h := S.shortSize r t p a c u hd z hn hc
  have h₂ := le_trans (by decide : 2 ≤ 16) (t.min_measure R)
  refine ⟨?_, le_rfl, ?_⟩
  · rw [shortSend, Query.localCost, Query.localCost, Query.localCost, Nat.add_zero, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Size.plus h₂ h (shortReserve_le t p a hn))
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact h

theorem short_within (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (S.short r t p a c u hd)
      ⟨t.measure R ^ (67 + r.operation), 1, t.measure R ^ 65⟩ := by
  have h := le_trans (by decide : 2 ≤ 16) (t.min_measure R)
  have hu := Size.up h (S.shortUnits_le t p a hn) (by decide : 10 ≤ 66)
  have he := Nat.mul_le_mul_right (t.measure R ^ r.operation) hu
  rw [← Nat.pow_add] at he
  have hw := Size.add h he (le_refl (t.measure R ^ (66 + r.operation)))
  rw [show 66 + r.operation + 1 = 67 + r.operation by omega] at hw
  apply Charges.raise _ hw le_rfl le_rfl
  apply Charges.charge
  split
  · exact Charges.done _
  · exact S.shortSend_within r t p a c u hd _ hn f hc

end GI.Tables.Fixed.Scope
