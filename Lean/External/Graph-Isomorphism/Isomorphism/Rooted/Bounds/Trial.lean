module

public import GIReduce.Graph.Rooted.Pair.Label
public import Isomorphism.Controller.Rooted
public import GIReduce.Graph.Controller.Widths

@[expose] public section

/-!
# Geometric and class bounds for a concrete rooted pair

The two input profiles supply an equal order and equal peak. Summing
the two single-source boundary counts bounds every layer, including
layers after one or both components have already been exhausted.
-/

namespace GI.Graph.Rooted.Pair

open Search

variable {n d w m : ℕ} {G H : SimpleGraph (Fin n)} {a b : Fin n} {r t : Rows n}

structure Trial (G H : SimpleGraph (Fin n)) (a b : Fin n) (w d m : ℕ) : Prop where
  one : 1 ≤ w
  volume : Nat.card (V G H a b) ≤ w
  width : ∀ k, flagDegree (U G H a b) (R G H a b) k ≤ w
  gamma : ∀ k, GammaHat d (liftGroup (stageGroup (U G H a b) (R G H a b) k))
  full : explored (U G H a b) (R G H a b) m = Set.univ
  small : w ≤ GI.Graph.width n
  count : m ≤ n

theorem trial (hr : Presents r G) (ht : Presents t H)
    (hs : componentSize r a = componentSize t b) (he : score r a = score t b) :
    Trial G H a b (score r a + score r a) (internalDegree r t) (componentSize r a) := by
  let x : At G a := ⟨a,rfl⟩
  let y : At H b := ⟨b,rfl⟩
  have sa : componentSize r a = Nat.card (At G a) := size_component hr (At G a) x
  have sb : componentSize t b = Nat.card (At H b) := size_component ht (At H b) y
  have ea : score r a = peak (At G a).toSimpleGraph x := score_component hr (At G a) x
  have eb : score r a = peak (At H b).toSimpleGraph y := he.trans (score_component ht (At H b) y)
  have volume : Nat.card (V G H a b) ≤ score r a + score r a := by
    rw [V,Nat.card_sum,← sa,← sb,← hs]
    exact Nat.add_le_add (size_le_score hr a) (size_le_score hr a)
  have rootsBound : (R G H a b).ncard = 2 := roots_ncard x y
  have two : 2 ≤ score r a + score r a :=
    rootsBound.ge.trans ((Set.ncard_le_card _).trans volume)
  refine ⟨by omega,volume,?_,?_,?_,?_,componentSize_bound r a⟩
  · intro k
    rw [U,R,sum_degree]
    exact Nat.add_le_add ((degree_le_peak _ x k).trans ea.ge) ((degree_le_peak _ y k).trans eb.ge)
  · intro k
    obtain ⟨g,h⟩ := (actualDegree_le_iff hr ht (internalDegree r t)).mp (le_max_right _ _)
    have gu : DegreeBound (U G H a b) (internalDegree r t) :=
      degreeBound_sum (degreeBound_component g (At G a)) (degreeBound_component h (At H b))
    exact lift_gammaHat gu (stage_gammaHat gu (rootsBound.le.trans
      (by unfold internalDegree; omega)) k)
  · exact explored_roots_eq_univ _ _ x y (At G a).connected_toSimpleGraph.preconnected
      (At H b).connected_toSimpleGraph.preconnected sa.ge (hs.trans sb).ge
  · have bound := score_bound r a
    unfold limit at bound
    unfold GI.Graph.width
    ring_nf at bound ⊢
    omega

theorem data_bound {f : StringSolver d} (hf : Compressed f) {q : Request d}
    (hw : w ≤ GI.Graph.width n) (h : Fits w q) :
    (replyBits q (f q)).length ≤ 409600*(n+2)^12 :=
  ((h.mono hw).replyBits_le hf).trans (width_bits n)

theorem request_bound {q : Request d} (hw : w ≤ GI.Graph.width n) (h : Fits w q) :
    q.payload.encode.length ≤ 409600*(n+2)^12 :=
  (h.mono hw).requestBits.trans (width_bits n)

end GI.Graph.Rooted.Pair
