module

public import GIReduce.Bound.SingleExponential.Inflation.Walk

@[expose] public section

/-!
# Visit counts for the normal walk

The sparse cutoff bounds the numbered search. The perfect-factor
solver on the other branch uses only the natural letters. All
elementary comparisons are billed for each singleton visit.
-/

noncomputable section
namespace GI.SingleExponential.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Recognition GI.Simple
open GI.Faithful.Inflated (Mode Chain AffineSolver listingExponent extent preparation)

variable {d k N : ℕ} {t : TopQuestion d} {B U : Slice t.J}

def envelope (d k N : ℕ) := (capacity d k N) ^ packetExponent k

theorem envelope_le (d k N : ℕ) : capacity d k N ≤ envelope d k N :=
  Nat.le_self_pow (by unfold packetExponent; omega) _

section

variable (hd : 5 ≤ d) (h : t.measure ≤ N)
include hd h

omit hd in
theorem degree_packet : t.J.degree + 1 ≤ envelope d k N := by
  have ht := t.degree_le
  exact (show t.J.degree + 1 ≤ t.measure by omega).trans
    (h.trans ((size_le d k N).trans (envelope_le d k N)))

theorem listing_le : listingBound d t.J.degree ≤ (envelope d k N) ^ listingExponent := by
  have h₂ : 2 ≤ envelope d k N := (by decide : 2 ≤ 16).trans
    ((enough k (t.min_measure.trans h)).trans (envelope_le _ _ _))
  have hs := (Nat.le_succ _).trans (degree_packet (k := k) h)
  have hx := Nat.pow_le_pow_left (Size.mul (Size.one h₂) (Size.one hs)) 4
  rw [← pow_mul] at hx
  exact Size.plus h₂ (Nat.pow_le_pow_left ((degree_le_work hd).trans
    ((parameter_le k (t.min_measure.trans h)).trans (envelope_le _ _ _))) _) hx

theorem recognition_bound (w : PerfectStep B U) (bound : ExceptionalOrder.{0} d orderPower) :
    (w.recover hd bound).2 ≤ (envelope d k N) ^ (listingExponent * 44) := by
  have he : envelope d k N ≤ (envelope d k N) ^ listingExponent :=
    Nat.le_self_pow (by unfold listingExponent; omega) _
  rw [pow_mul]
  exact w.search_bound hd bound ((enough k (t.min_measure.trans h)).trans
    ((envelope_le _ _ _).trans he)) ((degree_packet h).trans he)
    ((degree_le_work hd).trans ((parameter_le k (t.min_measure.trans h)).trans
      ((envelope_le _ _ _).trans he))) (listing_le hd h)

theorem threshold_bound : requestScale d ^ sparseExponent orderPower 0 ≤ envelope d k N := by
  apply le_trans _ (packet_bound hd (t.min_measure.trans h))
  apply le_trans _ (Nat.le_add_right _ 2)
  exact (Nat.pow_le_pow_left (Inflated.parameter d N) _).trans
    (Nat.pow_le_pow_right (Inflated.scale d N).P_pos (by unfold Inflated.exponentNeeded; omega))

theorem extent_bound (w : PerfectStep B U) (v : w.context.Seed) :
    extent w v orderPower ≤ (envelope d k N) ^ 8 := by
  have hN := t.min_measure.trans h
  have he : 16 ≤ envelope d k N := (enough k hN).trans (envelope_le _ _ _)
  have h₂ : 2 ≤ envelope d k N := by omega
  have hs := (Nat.le_succ _).trans (degree_packet (k := k) h)
  have hu := Nat.pow_le_pow_left hs 2
  have hv := Size.plus h₂ (Size.mul hu hu) (Size.mul (Size.one (by omega : 3 ≤ envelope d k N)) hu)
  have hm := (Nat.le_succ _).trans ((degree_le_work hd).trans
    ((parameter_le k hN).trans (envelope_le _ _ _)))
  exact Size.plus h₂ (Size.plus h₂ hv (Size.one (by omega : 1 ≤ envelope d k N)))
    (Size.plus h₂ (Size.one ((min_le_right _ _).trans (threshold_bound hd h)))
      (Nat.pow_le_pow_left hm 6))

theorem preparation_bound (w : PerfectStep B U) :
    preparation w orderPower ≤ (envelope d k N) ^ 97 := by
  have h₂ : 2 ≤ envelope d k N := (by decide : 2 ≤ 16).trans
    ((enough k (t.min_measure.trans h)).trans (envelope_le _ _ _))
  have ht := t.degree_le
  have hu : AtomSearch.units t.J.degree ≤ (envelope d k N) ^ 2 :=
    (grow h (AtomSearch.units_bound t.min_measure (by omega)) (by decide)).trans
      (Nat.pow_le_pow_left (envelope_le _ _ _) _)
  have hv := Nat.pow_le_pow_left (extent_bound (k := k) hd h w w.context.seed) 12
  rw [← pow_mul] at hv
  exact Size.plus h₂ hu hv

end

def setupExponent (k : ℕ) := packetExponent k * (max 97 (listingExponent * 44) + 1)

def stepExponent (k e : ℕ) := max 8 (max (setupExponent k) (directExponent k e) + 1)

variable (main : GI.CFSG.Factors) (hd : 5 ≤ d) (h : SmallIndex k N t) (he : t.J.cyclicLifts = [])
    (A : AffineSolver d k) (e : ℕ) (hb : t.J.cover.denominator ≤ B.group)
    (hu : B.group ≤ U.group) (m : Mode 0 B U) (z : t.AtSlice U)

include h in
theorem entry_visits : 2 ^ (6 * t.q) ≤ (capacity d k N) ^ 6 := by
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide : 0 < 2) t.short).trans
    (parameter_le k (t.min_measure.trans h.1))) _

theorem step_price :
    (step main hd h he A e hb hu m z).data.visits ≤ z.data.visits +
      (capacity d k N) ^ stepExponent k e := by
  have h₂ : 2 ≤ capacity d k N :=
    (by decide : 2 ≤ 16).trans (enough k (t.min_measure.trans h.1))
  have linear (v : B.VectorLayer U) :
      (Inflated.linear hu z (leaves t h he B U hb (v := v) A)).data.visits ≤
        z.data.visits + (capacity d k N) ^ stepExponent k e := by
    apply (Inflated.linear_visits hu z _).trans
    apply Nat.add_le_add_left
    exact Size.up h₂ (Size.mul (entry_visits h) (Size.plus h₂
      (Size.one (by omega : 1 ≤ capacity d k N)) (Size.one (reserve_le _ _ _)))) (le_max_left _ _)
  cases m with
  | basic m =>
    cases m with
    | listed hzero => exact False.elim ((width_pos hu).not_ge hzero)
    | linear _ v => exact linear v
  | vector v _ _ => exact linear v
  | chief w _ =>
    rw [step]
    unfold GI.Enumeration.Inflation.chief
    split
    · exact Nat.le_add_right _ _
    · rename_i x _
      apply Nat.add_le_add_left
      apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < capacity d k N)
        (le_max_right 8 (max (setupExponent k) (directExponent k e) + 1)))
      refine Size.plus h₂ ?_ (charge_bound main hd w h he x e)
      rw [setupExponent, pow_mul]
      exact Size.plus (h₂.trans (envelope_le _ _ _)) (preparation_bound hd h.1 w)
        (recognition_bound hd h.1 w _)

theorem walk_price (P : Chain 0 B) :
    (walk main hd h he A e hb P).data.visits ≤ P.levels * (capacity d k N) ^ stepExponent k e := by
  induction P with
  | done B ht =>
    rw [walk, Chain.levels, one_mul]
    exact (Inflated.entry_visits ht).trans (Size.up
      ((by decide : 2 ≤ 16).trans (enough k (t.min_measure.trans h.1)))
      (entry_visits h) (by unfold stepExponent; omega))
  | step B z m next ih =>
    rw [walk, Chain.levels, Nat.succ_mul]
    exact (step_price main hd h he A e hb z.strict.le m _).trans (Nat.add_le_add (ih _) le_rfl)

theorem outcome_price :
    (outcome main hd h he A e).data.visits ≤ (capacity d k N) ^ (1 + stepExponent k e) := by
  let P := Chain.build 0 (Slice.start t.J) le_rfl
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have hx := t.degree_le
  have hm := Nat.pow_le_pow_left (by omega : t.J.degree ≤ t.measure) 2
  have hu := Size.plus h₂ hm (Size.one (by omega : 1 ≤ t.measure))
  have hl := P.levels_bound.trans ((Size.up h₂ hu (by decide : 3 ≤ 26)).trans (measure_le (k := k) h.1))
  exact (walk_price main hd h he A e le_rfl P).trans (Size.mul (Size.one hl) le_rfl)

end GI.SingleExponential.Inflation
