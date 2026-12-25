module

public import GIReduce.Bound.Ordinary.Matching.Play

@[expose] public section

/-!
# Charges for pretests and return on a wide layer

The forward charge includes recognition, each slot-kernel test and
the independent product sift, even on a failed pretest. The return
charge covers the runtime guard on an arbitrary short list as well
as the full table reduction when the guard passes.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Bound GI.Faithful.Layer GI.Simple GI.Tables GI.Faithful.Inflated

def pretestPrice (a e : ℕ) : Monomial :=
  (Perfect.coordinates a).plus
    (Perfect.raise ((extent a).asWork.plus (extent a).asWork) (16+e))

def stepPrice (a : ℕ) (r : Rates) : Monomial :=
  (Perfect.raise (extent a).asWork (16+r.operation)).plus (work r (extent a))

variable {d a : ℕ} {j : Internal d} (F : Frame j) {hd : 5 ≤ d} {c q : Rules}
    {B U : Slice (j.single hd).J} (w : PerfectStep B U) (ord : ExceptionalOrder.{0} d a)

theorem independent_size (t : TopQuestion d) :
    (independent t).generators.length ≤ t.measure^108 := by
  simp only [independent,productGenerators,List.length_append,List.length_map]
  exact t.lists_le.trans (Nat.le_self_pow (by decide) _)

theorem model_width : (model w ord).width ≤ (extent a).eval (Scales.mk d).P j.measure := by
  have h : 16 ≤ (j.single hd).measure^108 :=
    (j.single hd).min_measure.trans (Nat.le_self_pow (by decide) _)
  exact Problem.width_le _ (h.trans (packet_extent j hd)) (points_extent j hd)
    (both_extent w ord) (grid_bound w ord) ((independent_size _).trans (packet_extent j hd))

def pretestFee (e : ℕ) :=
  preparation w a + (w.recover hd ord).2 + (F.m+1+(model w ord).width)^(16+e)

theorem pretest_bound (e : ℕ) :
    pretestFee F w ord e ≤ (pretestPrice a e).eval (Scales.mk d).F j.measure := by
  have hw := (extent a).work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) j.measure
  have hn := (by decide : 2 ≤ 16).trans j.min_measure
  have hp := (Scales.mk d).F_pos
  apply le_trans _ (Monomial.plus_eval _ _ hp hn)
  rw [Perfect.raise_eval]
  exact Nat.add_le_add (Perfect.coordinate_price w ord)
    (Nat.pow_le_pow_left ((Nat.add_le_add ((frame_extent F).trans hw)
      ((model_width w ord).trans hw)).trans (Monomial.plus_eval _ _ hp hn)) _)

variable {F w ord} {r : Rates} (T : Tables.Reduction r d)
    (P : Projection F c w ord) (A : Access c q r a j) (z : (j.single hd).Pairs)
    (f : ∀ u : F.Request q, u.val.Reply)

theorem step_bound (hp : T.Priced) (hz : (j.single hd).ShortList z) :
    (play T P A z).localCost f ≤ (stepPrice a r).eval (Scales.mk d).F j.measure ∧
      ((play T P A z).requests f).length ≤ (calls r (extent a)).eval (Scales.mk d).P j.measure := by
  unfold play
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  rename_i x hx
  have hw := P.width x (hz x hx)
  have ht := Monomial.plus_eval (Perfect.raise (extent a).asWork (16+r.operation))
    (work r (extent a)) (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure)
  have hg := Nat.pow_le_pow_left (hw.trans ((extent a).work_eval (sc := Scales.mk d)
    ((by decide : 2 ≤ 5).trans hd) _)) (16+r.operation)
  rw [Perfect.raise_eval] at ht
  simp only [Query.localCost,Query.requests]
  split
  · rename_i h
    obtain ⟨hw',hc⟩ := cost (P.problem x) T (fits P x A h) f hd hp hw
    simp only [Query.localCost_bind,Query.localCost,Query.requests_bind,Query.requests,
      Nat.add_zero,List.append_nil]
    exact ⟨(Nat.add_le_add hg hw').trans ht,hc⟩
  exact ⟨(Nat.add_le_add hg (Nat.zero_le _)).trans ht,Nat.zero_le _⟩

end GI.Faithful.Ordinary.Matching
