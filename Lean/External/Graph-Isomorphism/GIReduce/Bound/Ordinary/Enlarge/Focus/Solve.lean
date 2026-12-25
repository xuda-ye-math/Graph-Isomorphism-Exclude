module

public import GIReduce.Bound.Ordinary.Enlarge.Focus.Price

@[expose] public section

/-!
# Solving an independent marked stage

Each original cell uses l+1 slots including its merge. Their total
fits in the same square bound as the unmarked construction.
-/

namespace GI.Faithful.Linked.Input.Marked

open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

variable {G Q B : Type} [Group G] [Group Q] {d m s k n l a : ℕ} {t : Input d m s k n G Q}
    (D : t.Marked l a B)

variable {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}
    (T : Tables.Reduction r d) (H : Access t l F c r p a B)

variable [DecidableEq G] (f : ∀ u : F.Request c, u.val.Reply)

def calls := fun i j => D.call T H i j

def solve := (gather (D.calls T H)).bind (D.recover T H)

theorem short : Tables.Compact m ((D.solve T H).run f) := by
  rw [solve,Query.run_bind]
  exact D.recover_short T H _ f

theorem correct (ht : T.Correct) (hp : T.Priced) (hi : t.S.Independent)
    (hf : ∀ u ∈ (D.solve T H).requests f, u.val.Good (f u)) :
    values ((D.solve T H).run f) = t.solutions := by
  rw [solve,Query.requests_bind] at hf
  have he (i j : Fin k) :
      values ((gather (D.calls T H)).run f i j) = t.cell i j ∧
        Tables.Compact m ((gather (D.calls T H)).run f i j) := by
    rw [gather_at]
    exact ⟨D.call_exact T H i j f ht hp (fun u hu =>
      hf u (List.mem_append_left _ (entry_requests (D.calls T H) f i j hu))),
      D.call_short T H i j f⟩
  rw [solve,Query.run_bind]
  exact D.recover_exact T H _ f ht hp hi (fun i j => (he i j).1) (fun i j => (he i j).2)
    (fun u hu => hf u (List.mem_append_right _ hu))

theorem gather_price (hd : 5 ≤ d) (hp : T.Priced) :
    (gather (D.calls T H)).localCost f ≤ k^2 * ((l+1) * (entryWork r p).eval (Scales.mk d).F j.measure) ∧
    ((gather (D.calls T H)).requests f).length ≤
      k^2 * ((l+1) * (Matching.calls r (cube p)).eval (Scales.mk d).P j.measure) := by
  constructor
  · rw [gather,Query.localCost_bind,Query.localCost,Nat.add_zero,Tables.Collect.localCost,
      ← Tables.Layer.pairs_length]
    exact Query.map_sum_le _ _ _ (fun i _ => (D.call_price T H i.1 i.2 f hd hp).1)
  rw [gather,Query.requests_bind,Query.requests,List.append_nil,Tables.Collect.requests,
    ← Tables.Layer.pairs_length]
  exact Query.flatMap_length_le _ _ _ (fun i _ => (D.call_price T H i.1 i.2 f hd hp).2)

private theorem slot_count {w : ℕ} (h : k*(l+1) ≤ w) (e : ℕ) :
    k^2 * ((l+1) * e) ≤ w^2 * e := by
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  apply le_trans _ (Nat.pow_le_pow_left h 2)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

theorem priced (hd : 5 ≤ d) (hp : T.Priced) :
    (D.solve T H).localCost f ≤ (totalWork r p).eval (Scales.mk d).F j.measure ∧
    ((D.solve T H).requests f).length ≤ (totalCalls r p).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc⟩ := D.gather_price T H f hd hp
  obtain ⟨hw',hc'⟩ := D.recover_priced T H ((gather (D.calls T H)).run f) f hd hp
  have hn := (by decide : 2 ≤ 16).trans j.min_measure
  have hk := H.pad.trans (p.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)
  rw [solve,Query.localCost_bind,Query.requests_bind,List.length_append]
  constructor
  · apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos hn)
    rw [Monomial.product_eval,Perfect.raise_eval]
    exact Nat.add_le_add (hw.trans (slot_count hk _)) hw'
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos hn)
  rw [Monomial.product_eval,Perfect.raise_eval]
  exact Nat.add_le_add (hc.trans (slot_count H.pad _)) hc'

end GI.Faithful.Linked.Input.Marked
