module

public import GIReduce.Bound.Ordinary.Layers.Survey

@[expose] public section

/-!
# Submitting the quotient after the mixed search

The top allowance is tested using only computable orders. A full
run automatically passes that test. An incomplete one may also pass
if the remaining upper quotient is small enough.
-/

namespace GI.Faithful.Ordinary.Layers

open GI.Bound GI.Faithful.Layer

variable {d a b : ℕ} {j : Internal d} (F : Frame j) (hd : 5 ≤ d) (c : Rules)

abbrev frontier := (j.single hd).segment (start F hd c).last (start F hd c).ascending

theorem frontier_index :
    (frontier F hd c).pureTop.J.logIndex = (frontier F hd c).pureTop.topLog := by
  let J := (frontier F hd c).pureTop.J
  have he : J.cyclicLifts = [] := rfl
  have h : J.subgroup = ⊥ := by
    rw [TopBase.subgroup,he,List.map_nil]
    simp [listGroup]
  change Nat.clog 2 (Nat.card (J.cover.denote ⧸ J.subgroup)) = Nat.clog 2 (Nat.card J.cover.denote)
  rw [← Subgroup.index_eq_card,h,Subgroup.index_bot]

private theorem cascade {x y z a b : ℕ} (h : x ≤ y^a) (k : y ≤ z^b) :
    x ≤ z^(b*a) := by
  rw [pow_mul z]
  exact h.trans (Nat.pow_le_pow_left k _)

private theorem segment_length :
    (frontier F hd c).pureTop.measure ≤ (j.single hd).measure^(26*14) :=
  cascade (frontier F hd c).pure_length ((j.single hd).segment_measure _ (start F hd c).ascending)

theorem frontier_length :
    (frontier F hd c).pureTop.measure ≤ j.measure^packetExponent := by
  unfold packetExponent
  exact cascade (segment_length F hd c) (j.single_size hd)

theorem frontier_bits :
    (frontier F hd c).pureTop.measure ≤ packetPrice.eval (Scales.mk d).P j.measure := by
  rw [packetPrice,Monomial.eval,pow_zero,one_mul]
  exact frontier_length F hd c

def Fits : Prop :=
  (frontier F hd c).pureTop.topLog ≤ (F.topLog + F.mean + 1) *
    c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) ∧
  (F.topLog = 0 → (frontier F hd c).pureTop.topLog ≤ (d+2+Nat.clog 2 j.measure)^c.index)

def upperCount := Nat.clog 2 (frontier F hd c).pureTop.J.order

theorem upperCount_eq : upperCount F hd c = (frontier F hd c).pureTop.topLog := by
  rw [upperCount,TopBase.order_eq]
  rfl

instance fitsTest : Decidable (Fits F hd c) :=
  decidable_of_iff
    (upperCount F hd c ≤ (F.topCount hd + F.meanCount hd + 1) *
      c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) ∧
     (F.topCount hd = 0 → upperCount F hd c ≤ (d+2+Nat.clog 2 j.measure)^c.index))
    (by rw [F.topCount_eq,F.meanCount_eq,upperCount_eq]; rfl)

variable {q : Rules}

theorem allowed (s : Access c q j a b) (h : Fits F hd c) :
    F.Allowed q (frontier F hd c).pureTop := by
  refine ⟨(frontier_bits F hd c).trans s.packet,h.1.trans ?_,?_,?_⟩
  · rw [s.ambient]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.add_le_add_left F.mean_bound _) _)
  · exact Nat.mul_pos (Nat.succ_pos _)
      (q.base.pos (Scales.mk d).P_pos (Nat.succ_pos _))
  · rw [frontier_index,← s.index]
    exact h.2

private theorem quotient_order {G : Type} [Group G] {U V : Subgroup G}
    (h : U = V) : Nat.card (G ⧸ U) = Nat.card (G ⧸ V) := by rw [h]

theorem fits_of_reached (h : (start F hd c).last.group = F.kernel) : Fits F hd c := by
  have he : (frontier F hd c).pureTop.topLog = F.topLog :=
    congrArg (Nat.clog 2) (quotient_order (G := j.cover.group) h)
  unfold Fits
  rw [he]
  constructor
  · apply (Nat.le_mul_of_pos_right _
      (c.ambient.pos (Scales.mk d).P_pos (Nat.succ_pos (Nat.clog 2 j.measure)))).trans'
    exact (Nat.le_add_right _ _).trans (Nat.le_succ _)
  · intro h₀
    rw [h₀]
    exact Nat.zero_le _

end GI.Faithful.Ordinary.Layers
