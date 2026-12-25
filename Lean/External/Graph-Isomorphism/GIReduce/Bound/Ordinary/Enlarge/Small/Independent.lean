module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Recover

@[expose] public section

/-!
# Independent matching in the local factor

This is the marked comparison used for a rooted ball in S1.
Every row pair is tested on the two compact controls, then the
compatible table is solved on the marked root action.
-/

namespace GI.Faithful.Linked.Input.Focus

open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

variable {G Q : Type} [Group G] [Group Q] {d m s k n a : ℕ} {t : Input d m s k n G Q}
    (D : t.Focus a)

variable {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}
    (T : Tables.Reduction r d) (H : Ready t F c r p a)

variable [DecidableEq G] (f : ∀ u : F.Request c, u.val.Reply)

def calls := fun i j => D.send T H i j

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
    exact ⟨D.send_exact T H i j f ht hp (fun u hu =>
      hf u (List.mem_append_left _ (entry_requests (D.calls T H) f i j hu))),
      D.send_short T H i j f⟩
  rw [solve,Query.run_bind]
  exact D.recover_exact T H _ f ht hp hi (fun i j => (he i j).1) (fun i j => (he i j).2)
    (fun u hu => hf u (List.mem_append_right _ hu))

theorem gather_price (hd : 5 ≤ d) (hp : T.Priced) :
    (gather (D.calls T H)).localCost f ≤ k^2 * (entryWork r p).eval (Scales.mk d).F j.measure ∧
    ((gather (D.calls T H)).requests f).length ≤
      k^2 * (Matching.calls r (cube p)).eval (Scales.mk d).P j.measure := by
  constructor
  · rw [gather,Query.localCost_bind,Query.localCost,Nat.add_zero,Tables.Collect.localCost,
      ← Tables.Layer.pairs_length]
    exact Query.map_sum_le _ _ _ (fun i _ => (D.send_priced T H i.1 i.2 f hd hp).1)
  rw [gather,Query.requests_bind,Query.requests,List.append_nil,Tables.Collect.requests,
    ← Tables.Layer.pairs_length]
  exact Query.flatMap_length_le _ _ _ (fun i _ => (D.send_priced T H i.1 i.2 f hd hp).2)

theorem priced (hd : 5 ≤ d) (hp : T.Priced) :
    (D.solve T H).localCost f ≤ (totalWork r p).eval (Scales.mk d).F j.measure ∧
    ((D.solve T H).requests f).length ≤ (totalCalls r p).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc⟩ := D.gather_price T H f hd hp
  obtain ⟨hw',hc'⟩ := D.recover_priced T H ((gather (D.calls T H)).run f) f hd hp
  have hn := (by decide : 2 ≤ 16).trans j.min_measure
  have hk : k ≤ p.eval (Scales.mk d).P j.measure := (le_of_lt t.dimensions.2.2.1).trans H.width
  rw [solve,Query.localCost_bind,Query.requests_bind,List.length_append]
  constructor
  · apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos hn)
    rw [Monomial.product_eval,Perfect.raise_eval]
    exact Nat.add_le_add (hw.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (hk.trans (p.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)) _))) hw'
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos hn)
  rw [Monomial.product_eval,Perfect.raise_eval]
  exact Nat.add_le_add (hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _))) hc'

end GI.Faithful.Linked.Input.Focus
