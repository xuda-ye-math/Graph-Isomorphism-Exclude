module

public import GIReduce.Bound.Ordinary.Enlarge.Focus.Cell

@[expose] public section

/-!
# Pricing the extra labels

One merge is charged separately for each original cell. Its work
fits in one extra entry slot. Thus a family of l secondary labels
costs at most l+1 slots even if every branch succeeds.
-/

namespace GI.Faithful.Linked.Input.Marked

open GI.Bound GI.Faithful.Ordinary

variable {G Q B : Type} [Group G] [Group Q]
    {d m s k n l a : ℕ} {t : Input d m s k n G Q} (D : t.Marked l a B)
    {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}

private theorem slot {w : ℕ} (hw : 2 ≤ w)
    (h : w ≤ p.eval (Scales.mk d).P j.measure) (hd : 5 ≤ d) :
    w^(16+r.operation) ≤ (entryWork r p).eval (Scales.mk d).F j.measure := by
  have hc : w ≤ (cube p).eval (Scales.mk d).P j.measure := by
    rw [cube,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
    exact h.trans (Nat.le_self_pow (by decide) _)
  have h' := hc.trans ((cube p).work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)
  rw [entryWork]
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  apply le_trans _ (Nat.le_add_left _ _)
  rw [Matching.work,Monomial.substitute_eval]
  apply le_trans _ (Monomial.mono_size _ _ h')
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos hw)
  apply le_trans _ (Nat.le_add_right _ _)
  rw [Monomial.eval,pow_zero,one_mul]
  apply Nat.pow_le_pow_right (by omega : 0 < w)
  change 16+r.operation ≤ Matching.Problem.exponent r.operation
  unfold Matching.Problem.exponent
  omega

variable [DecidableEq G] (T : Tables.Reduction r d) (H : Access t l F c r p a B) (i j' : Fin k)
    (f : ∀ u : F.Request c, u.val.Reply)

theorem call_price (hd : 5 ≤ d) (hp : T.Priced) :
    (D.call T H i j').localCost f ≤
      (l+1) * (entryWork r p).eval (Scales.mk d).F j.measure ∧
    ((D.call T H i j').requests f).length ≤
      (l+1) * (Matching.calls r (cube p)).eval (Scales.mk d).P j.measure := by
  have h (q : Fin l) := (D.probe i).send_priced T (D.expanded H)
    (finProdFinEquiv (j',q)) f hd hp
  constructor
  · rw [call,Query.localCost,Query.localCost_bind,Query.localCost,Nat.add_zero,
      branches,Tables.Collect.localCost,Nat.succ_mul,Nat.add_comm]
    apply Nat.add_le_add _ (slot D.mark.expanded.minWidth (D.expanded H).width hd)
    conv_rhs => rw [← List.length_finRange (n := l)]
    exact Query.map_sum_le _ _ _ fun q _ => (h q).1
  rw [call,Query.requests,Query.requests_bind,Query.requests,List.append_nil,
    branches,Tables.Collect.requests,Nat.succ_mul]
  apply le_trans _ (Nat.le_add_right _ _)
  conv_rhs => rw [← List.length_finRange (n := l)]
  exact Query.flatMap_length_le _ _ _ fun q _ => (h q).2

end GI.Faithful.Linked.Input.Marked
