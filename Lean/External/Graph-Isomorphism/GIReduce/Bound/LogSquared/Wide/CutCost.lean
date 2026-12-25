module

public import GIReduce.Bound.LogSquared.Wide.Cut

@[expose] public section

/-!
# Charges for the first pass including restriction of the ambient group
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G H : Type} [Group G] [Group H] {d D s q : ℕ}
open GI.Bound GI.Faithful.Ordinary
variable {w e : ℕ} {c : Rules} {j : Internal d} {F : Frame j}
variable {a b m u i l : ℕ}

open GI.LogSquaredBudget (sum product power)
variable (A : Solver c d w) (hd : 5 ≤ d) (e : ℕ) {x : Faithful.Input d}
    (t : Terminal x cutMonomial) (ht : Sharp t) (hs : 1 ≤ x.degree)
    (f : ∀ j : Quartic.First (params c w e) x, j.val.Reply)

theorem perform_cost :
    (perform A hd e t ht hs).localCost f =
      t.conversionFee e + (A.expand _ t.frame (cut_exact t)).totalCost
        (Query.induced (convert hd e t ht hs) f) (fun z => z.val.measure^(16+e)) := by
  simp only [perform,Query.localCost,Query.localCost_bind,Nat.add_zero,
    Query.localCost_substitute,convert,Query.totalCost]

theorem cut_priced (ha : Priced A a b m u) (hl : d < x.degree) :
    (perform A hd e t ht hs).localCost f ≤
      LogSquaredBudget (Exact.cutA c a b e) (Exact.cutB c b m e) x.degree d ∧
    ((perform A hd e t ht hs).requests f).length ≤ (x.degree+2)^(2*m) ∧
    ∀ j ∈ (perform A hd e t ht hs).requests f,
      d+2+j.val.degree ≤ (x.degree+2)^(2*u) ∧ j.val.Compact ∧
      First (params c w e).domains d x.degree j.val.measure j.val.logOrder := by
  rw [perform_cost,Query.totalCost,requests,List.length_map]
  obtain ⟨hw,hc,hv⟩ := ha.trace _ t.promote.compact t.frame (cut_exact t)
    (Query.induced (convert hd e t ht hs) f)
  have hc' := hc.trans ((Nat.pow_le_pow_left (Exact.small_cover _ _ hl) m).trans
    (pow_mul (x.degree+2) 2 m).ge)
  refine ⟨sum ((t.conversionFee_bound e).trans (Exact.ordinary _ d _))
    (sum (hw.trans (nested (anchor_le t (scale d)))) ?_),hc',?_⟩
  · refine (Query.map_sum_le _ _ _ ?_).trans
      (product (hc'.trans (Exact.ordinary _ d _)) (power (le_refl
        (LogSquaredBudget c.prices.bits.param (c.prices.bits.size*5) x.degree d)) (16+e)))
    intro z _
    apply Nat.pow_le_pow_left
    rw [LogSquaredBudget.scale,mul_comm c.prices.bits.size,pow_mul]
    exact z.property.bits.trans (c.prices.bits.mono_size _ (by
      simpa only [Rules.anchor,Monomial.eval,pow_zero,one_mul] using anchor_le t (scale d)))
  intro j hj
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
  exact ⟨(hv z hz).trans ((Nat.pow_le_pow_left (Exact.small_cover _ _ hl) u).trans
    (pow_mul (x.degree+2) 2 u).ge),first_compact _ z.property.classOK,cut_shape t e ht hs z⟩

end GI.LogSquared.Wide
