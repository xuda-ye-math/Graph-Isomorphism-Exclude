module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Reserve
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Convert

@[expose] public section

/-!
# Prices for terminal tables on a relative group

The top order of the short request is the order of the denoted
group, even when the presenting permutation cover has a large
invisible kernel. The reached path separately bounds the quotient
and its kernel. The bit and degree bounds use the vector cover.
-/

namespace GI.Faithful.Ordinary.Frame.Quartic.RelativeRate

open GI.Bound GI.Tasks GI.Height GI.Simple GI.Tables GI.Vector.Homogeneous

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {r : Rates}

def tariff (t : Raised.Plan) (r : Rates) : Rules where
  prices := ⟨((Table.price r).work.plus ⟨0,32768⟩).substitute (Reserve.size t).asWork,
    (Table.price r).calls.substitute (Reserve.size t), Matching.bits r (Reserve.size t)⟩
  ambient := Raised.increase t.depth
  base := Matching.base r (Reserve.size t)
  index := t.depth

theorem work (hd : 5 ≤ d) (h : Raised.Late.Fits j (tariff t r) t.other)
    (hn : 2 ≤ vectorSize t j) :
    (Table.price r).work.eval (Scales.mk d).F (vectorSize t j) + (vectorSize t j)^32768 ≤
      localWork t.other j := by
  apply le_trans _ (h.localWork.trans (previous_work hd _ _))
  let m := (Table.price r).work.plus ⟨0,32768⟩
  change _ ≤ (m.substitute (Reserve.size t).asWork).eval _ _
  rw [Monomial.substitute_eval]
  have hb := (Reserve.size t).work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd)
    j.measure
  rw [Reserve.size_eval] at hb
  apply le_trans _ (m.mono_size _ hb)
  have ht := Monomial.plus_eval (Table.price r).work ⟨0,32768⟩ (Scales.mk d).F_pos hn
  simpa only [Monomial.eval,pow_zero,one_mul] using ht

theorem calls (h : Raised.Late.Fits j (tariff t r) t.other) :
    (Table.price r).calls.eval (Scales.mk d).P (vectorSize t j) ≤ localCalls t.other j := by
  apply le_trans _ h.localCalls
  change _ ≤ ((Table.price r).calls.substitute (Reserve.size t)).eval _ _
  rw [Monomial.substitute_eval,Reserve.size_eval]

variable [Fact p.Prime] {P : Type} [Fintype P] {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w v) (path : Mixed.Reached R e A.profile)
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) (price : Mixed.Budget t e)

include path models est price in
theorem order :
    Nat.clog 2 (Nat.card A.G) ≤ R.scale *
      (Raised.increase t.depth).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) := by
  have hq : Nat.clog 2 (Nat.card A.Q) ≤ R.topLog + CurrentTop.parameter d j.measure ^ t.depth :=
    Mixed.Reached.top path models est price
  have hk : Nat.clog 2 (Nat.card A.top.ker) ≤ R.maxLog := path.localOrder
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup A.top.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange A.top).toEquiv,
    MonoidHom.range_eq_top.mpr A.projects,Subgroup.card_top]
  apply le_trans _ (Nat.mul_le_mul_left _ (Raised.increase_eval j t.depth))
  rw [Nat.mul_add,Nat.mul_one]
  have hs : 0 < R.scale := Nat.succ_pos _
  have hm := Nat.le_mul_of_pos_left (CurrentTop.parameter d j.measure ^ t.depth) hs
  apply le_trans _ (show Nat.clog 2 (Nat.card A.Q) + Nat.clog 2 (Nat.card A.top.ker) ≤ _ from
    by unfold Frame.scale at *; omega)
  exact Monomial.log_product _ _

theorem limits (h : Raised.Late.Fits j (tariff t r) t.other)
    (A : Relative N u w v) (path : Mixed.Reached R e A.profile)
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) (price : Mixed.Budget t e)
    {G : Type} [Group G] {k s : ℕ} {M : Numbered k s G} {μ : G →* A.G}
    (H : Terminal.Hint d M μ)
    (hi : R.topLog = 0 → H.top.logIndex ≤ (d+2+Nat.clog 2 j.measure)^t.depth) :
    Terminal.Limits R t.rules r H (vectorSize t j) := by
  have U := h.toRulesWithin.trans (t.other_within j)
  have hm : vectorSize t j ≤ (Matching.packet (Reserve.size t)).eval (Scales.mk d).P j.measure := by
    rw [Matching.packet_eval,Reserve.size_eval]
    exact Nat.le_self_pow (by decide) _
  refine ⟨?_,(order A path models est price).trans (Nat.mul_le_mul_left _ U.ambient),?_,?_⟩
  · apply le_trans _ U.bits
    change _ ≤ (Matching.bits r (Reserve.size t)).eval _ _
    rw [Matching.bits,Matching.packet_eval,Monomial.substitute_eval]
    exact Nat.pow_le_pow_left (r.localPrice.bits.mono_size _ hm) _
  · apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos R.maxLog))
    apply le_trans _ U.base
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos (Frame.log_pos j))
    rw [Monomial.substitute_eval]
    refine Nat.add_le_add (r.auxiliary.mono_size _ ?_) (by simp [Monomial.eval])
    rw [Matching.logs,Monomial.eval,pow_one]
    exact (Matching.packet (Reserve.size t)).log_substitute _ hm
  · intro hz
    exact (hi hz).trans (Nat.pow_le_pow_right (by omega) U.index)

end GI.Faithful.Ordinary.Frame.Quartic.RelativeRate
