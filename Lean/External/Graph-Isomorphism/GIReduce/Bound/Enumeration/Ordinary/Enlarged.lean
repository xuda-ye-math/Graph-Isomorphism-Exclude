module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GIReduce.Vector.Homogeneous.Quartic.Enlarged.Aggregate

@[expose] public section

/-!
# Cost of paired matching at an enlarged top
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound

export GI.Faithful.Ordinary.Frame.Quartic (paired)

variable {d e : ℕ} {t : Raised.Plan}

private theorem sixth_reserve {T N : ℕ} {p : Monomial} (h : 2 ≤ p.eval T N) :
    6 ≤ ((Monomial.mk 0 4).substitute p).eval T N := by
  rw [Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact (by decide : 6 ≤ 2^4).trans (Nat.pow_le_pow_left h _)

private theorem sixth_size (h : Mixed.Budget t e) (j : Internal d) :
    2 ≤ t.domain.eval (Scales.mk d).P j.measure :=
  ((by decide : 2 ≤ 16).trans j.min_measure).trans
    ((Mixed.packet_original d _ e).trans (h.domain d _))

theorem half_stage_work (hd : 5 ≤ d) (h : Mixed.Budget t e) (j : Internal d) :
    localWork t.other j ≤ work t j / 6 := by
  have hf := GI.Enumeration.work_pos d
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  have hm := (sixth_size h j).trans
    (t.domain.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)
  have hq := hm.trans (GI.Enumeration.old_eval_le hd _ _)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 6),Nat.mul_comm]
  apply le_trans _ (Monomial.plus_eval _ _ hf h2)
  apply le_trans _ (Nat.le_add_left _ _)
  rw [Monomial.product_eval]
  exact Nat.mul_le_mul (sixth_reserve hq)
    ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ hf h2))

theorem half_stage_calls (h : Mixed.Budget t e) (j : Internal d) :
    localCalls t.other j ≤ calls t j / 6 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 6),Nat.mul_comm]
  change _ ≤ t.totalCalls.eval (Scales.mk d).P j.measure
  rw [Raised.Plan.totalCalls,Monomial.product_eval]
  exact Nat.mul_le_mul (sixth_reserve (sixth_size h j))
    ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).P_pos
      ((by decide : 2 ≤ 16).trans j.min_measure)))

end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Linked.Panel

open GI.Bound GI.Simple GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Stage GI.Faithful.Ordinary.Frame.Enumeration

variable {G H Q : Type} [Group G] [Group H] [Group Q] {d a s k w n e : ℕ}
    {D : Window Q k n} (P : Panel D G) (B : Panel D H)
    (M : Numbered d (s+n) G) (N : Numbered d (s+n) H) (U : Numbered d s Q)
    {j : Internal d} {R : Frame j} {p : Monomial} {r : Tables.Rates} {c : Rules}

theorem reached_enumeration_priced {t : Raised.Plan} (hd : 5 ≤ d) (ha : 126 ≤ t.a)
    (budget : Mixed.Budget t e) (allotted : Raised.Late.Available t (lateTable t) j)
    (hs : s ≤ (OrbitSolver.domain t).eval (Scales.mk d).P j.measure)
    (hk : k ≤ ((OrbitSolver.domain t).eval (Scales.mk d).P j.measure)^(13*12))
    (hw : w ≤ (R.maxLog + 1) * (Scales.mk d).P^(33+t.a))
    (ht : Nat.clog 2 (Nat.card Q) ≤ R.topLog + CurrentTop.parameter d j.measure ^ t.depth)
    (hn : n = k*w) (hr : ∀ i, Nat.card {p : Fin n // D.owner p = i} ≤ w) :
    (P.paired B M N U).FocusOptions R t.rules t.rates
      (Raised.width t.a (OrbitSolver.domain t)) w ∧
    (Paired.work t.rates (Raised.width t.a (OrbitSolver.domain t))).eval (Scales.mk d).F
      j.measure ≤ work t j / 6 ∧
    (Input.linkedCalls t.rates (Raised.width t.a (OrbitSolver.domain t))).eval (Scales.mk d).P
      j.measure ≤ calls t j / 6 := by
  have fits := Quartic.paired allotted
  have permit := (Paired.supplied t.a (OrbitSolver.domain t) t.depth t.rates j).widen
    (fits.toRulesWithin.trans (t.other_within j))
  exact ⟨P.reached_options B M N U ha (budget.self_raised R) permit hs hk hw ht hn hr,
    fits.localWork.trans ((previous_work hd t.other j).trans (half_stage_work hd budget j)),
    fits.localCalls.trans (half_stage_calls budget j)⟩

end GI.Faithful.Linked.Panel

namespace GI.Faithful.Linked.Panel

open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Enumeration

variable {G H Q : Type} [Group G] [Group H] [Group Q] {d s n e m : ℕ}
    {D : Window Q 1 n} (P : Panel D G) (B : Panel D H)
    (M : Numbered d (s+n) G) (N : Numbered d (s+n) H) (U : Numbered d s Q)
    {j : Internal d} {R : Frame j} {t : Raised.Plan}

theorem aggregate_enumeration_priced (hd : 5 ≤ d) (ha : 126 ≤ t.a)
    (budget : Mixed.Budget t e) (allotted : Raised.Late.Available t (lateTable t) j)
    (hs : s ≤ (OrbitSolver.domain t).eval (Scales.mk d).P j.measure)
    (hm : m ≤ 2 * R.maxLog) (hw : 2*n ≤ m * (Scales.mk d).P^(33+t.a))
    (ht : Nat.clog 2 (Nat.card Q) ≤ R.topLog + CurrentTop.parameter d j.measure ^ t.depth) :
    (P.paired B M N U).FocusOptions R t.rules t.rates
      (Raised.width t.a (OrbitSolver.domain t)) n ∧
    (Paired.work t.rates (Raised.width t.a (OrbitSolver.domain t))).eval (Scales.mk d).F
      j.measure ≤ work t j / 6 ∧
    (Input.linkedCalls t.rates (Raised.width t.a (OrbitSolver.domain t))).eval (Scales.mk d).P
      j.measure ≤ calls t j / 6 := by
  have hL := j.min_measure.trans (budget.self_raised R).measure
  have hk := ((by decide : 1 ≤ 16).trans hL).trans
    (Nat.le_self_pow (by decide : 13*12 ≠ 0) _)
  have hh := hw.trans (Nat.mul_le_mul_right _ hm)
  rw [Nat.mul_assoc] at hh
  have hn := (Nat.le_of_mul_le_mul_left hh (by decide : 0 < 2)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))
  refine P.reached_enumeration_priced B M N U hd ha budget allotted hs hk hn ht (one_mul n).symm ?_
  intro i
  exact (Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun z => D.owner z = i))).trans
    (Nat.card_fin _).le

end GI.Faithful.Linked.Panel
