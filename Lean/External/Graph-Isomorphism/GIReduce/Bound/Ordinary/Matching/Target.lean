module

public import GIReduce.Bound.Ordinary.Matching.Survey
public import GIReduce.Bound.Ordinary.Layers.Resume

@[expose] public section

/-!
# The upper quotient of an extended path

This packet has the same polynomial bound as an ordinary layer
packet. The new upper group is a quotient of the previous endpoint.
Consequently a successful previous order test remains successful.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Bound GI.Faithful.Layer GI.Simple GI.Tables

variable {d a b : ℕ} {j : Internal d} (F : Frame j) (hd : 5 ≤ d)
    (c : Rules) (ord : ExceptionalOrder.{0} d a)

abbrev frontier := (j.single hd).segment (start F hd c ord).last (start F hd c ord).ascending

theorem frontier_index :
    (frontier F hd c ord).pureTop.J.logIndex = (frontier F hd c ord).pureTop.topLog := by
  let J := (frontier F hd c ord).pureTop.J
  have he : J.cyclicLifts = [] := rfl
  have h : J.subgroup = ⊥ := by
    rw [TopBase.subgroup,he,List.map_nil]
    simp [listGroup]
  change Nat.clog 2 (Nat.card (J.cover.denote ⧸ J.subgroup)) = Nat.clog 2 (Nat.card J.cover.denote)
  rw [← Subgroup.index_eq_card,h,Subgroup.index_bot]

private theorem cascading {x y z i k : ℕ} (h : x ≤ y^i) (t : y ≤ z^k) :
    x ≤ z^(k*i) := by
  rw [pow_mul]
  exact h.trans (Nat.pow_le_pow_left t _)

private theorem intermediate :
    (frontier F hd c ord).pureTop.measure ≤ (j.single hd).measure^(26*14) :=
  cascading (frontier F hd c ord).pure_length
    ((j.single hd).segment_measure _ (start F hd c ord).ascending)

theorem frontier_length :
    (frontier F hd c ord).pureTop.measure ≤ j.measure^packetExponent := by
  unfold packetExponent
  exact cascading (intermediate F hd c ord) (j.single_size hd)

def upperCount := Nat.clog 2 (frontier F hd c ord).pureTop.J.order

theorem upperCount_eq : upperCount F hd c ord = (frontier F hd c ord).pureTop.topLog := by
  rw [upperCount,TopBase.order_eq]
  rfl

def Fits := Affordable F hd c (upperCount F hd c ord)

instance : Decidable (Fits F hd c ord) := by unfold Fits; infer_instance

theorem upper_le :
    upperCount F hd c ord ≤ (Layers.frontier F hd c).pureTop.topLog := by
  rw [upperCount_eq]
  apply Nat.clog_mono_right
  change Nat.card ((j.single hd).J.cover.group ⧸ (start F hd c ord).last.group) ≤
    Nat.card ((j.single hd).J.cover.group ⧸ (Layers.start F hd c).last.group)
  rw [← Subgroup.index_eq_card,← Subgroup.index_eq_card]
  exact Nat.le_of_dvd (by rw [Subgroup.index_eq_card]; exact Nat.card_pos)
    (Subgroup.index_dvd_of_le (extends_last ord (Layers.start F hd c)))

theorem fits_of_mixed (h : Layers.Fits F hd c) : Fits F hd c ord := by
  apply Affordable.mono F hd c _ (upper_le F hd c ord)
  rw [Affordable,F.topCount_eq,F.meanCount_eq]
  exact h

private theorem quotient_order {G : Type} [Group G] {U V : Subgroup G}
    (h : U = V) : Nat.card (G ⧸ U) = Nat.card (G ⧸ V) := by rw [h]

theorem fits_of_reached (h : (start F hd c ord).last.group = F.kernel) : Fits F hd c ord := by
  apply affordable_of_slots
  rw [upperCount_eq]
  exact (congrArg (Nat.clog 2) (quotient_order (G := j.cover.group) h)).le

variable {q : Rules} {r : Rates}

theorem allowed (s : Kit c q r j a b) (h : Fits F hd c ord) :
    F.Allowed q (frontier F hd c ord).pureTop := by
  rw [Fits,Affordable,upperCount_eq,F.topCount_eq,F.meanCount_eq] at h
  refine ⟨?_,h.1.trans ?_,?_,?_⟩
  · apply le_trans _ s.prior.packet
    rw [packetPrice,Monomial.eval,pow_zero,one_mul]
    exact frontier_length F hd c ord
  · rw [s.prior.ambient]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_left F.mean_bound _) _)
  · exact Nat.mul_pos (Nat.succ_pos _) (q.base.pos (Scales.mk d).P_pos (Nat.succ_pos _))
  · rw [frontier_index,← s.prior.index]
    exact h.2

variable (z : (frontier F hd c ord).pureTop.Reply)

def resume : (j.single hd).Pairs :=
  (j.single hd).recoverAt _ (start F hd c ord).ascending ((frontier F hd c ord).read z)

theorem resume_short : (j.single hd).ShortList (resume F hd c ord z) :=
  fun _ h => Layers.recovered_length (j.single hd) _ (start F hd c ord).ascending z h

theorem resume_valid (hz : (frontier F hd c ord).pureTop.Good z) :
    (j.single hd).Valid (start F hd c ord).last (resume F hd c ord z) :=
  ((j.single hd).initial _ (start F hd c ord).ascending
    ((frontier F hd c ord).read_good z hz).1).exact

def responseFee (e : ℕ) := (frontier F hd c ord).pureTop.measure^(8+e)

theorem response_price (e : ℕ) :
    responseFee F hd c ord e ≤ (reading e).eval (Scales.mk d).F j.measure := by
  rw [reading,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  apply Nat.pow_le_pow_left
  rw [packetPrice,Monomial.eval,pow_zero,one_mul]
  exact frontier_length F hd c ord

end GI.Faithful.Ordinary.Matching
