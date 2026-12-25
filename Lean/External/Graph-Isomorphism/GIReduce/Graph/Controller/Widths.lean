module

public import GIReduce.Graph.RequestBounds

@[expose] public section

/-!
# Geometric widths of the rooted tests

The old vertices and the incidence flags determine the first degree.
Once the union order is available, no generator list, ordered-pair
domain or color can force a larger width than these first degrees.
-/

namespace GI.Graph

variable {V : Type} [Finite V] {d k w : ℕ}
  {G : SimpleGraph V} {R : Set V} {f : StringSolver d}

noncomputable def flagDegree (G : SimpleGraph V) (R : Set V) (k : ℕ) : ℕ :=
  Nat.card ((explored G R k) ⊕ Flag G R k)

theorem flagDegree_eq : flagDegree G R k =
    (explored G R k).ncard + Nat.card (Flag G R k) := by
  rw [flagDegree, Nat.card_sum, Nat.card_coe_set_eq]

theorem layer_degrees (h : GammaHat d (liftGroup (stageGroup G R k)))
    (s : Generators (stageGroup G R k)) (hs : ∀ q ∈ (layerPlan h s).requests f, Fits w q) :
    flagDegree G R k ≤ w ∧ (explored G R (k+1)).ncard ≤ w := by
  let a := endpointRequest h (liftGenerators le_rfl s)
  let b := colorRequest h (f a)
  let c := edgeRequest h (f b)
  change ∀ q ∈ [a,b,c], Fits w q at hs
  have hb : Nat.card ((explored G R k) ⊕ (frontier G R k)) ≤ w :=
    (hs b (by simp)).degree
  rw [Nat.card_congr (partition G R k), Nat.card_coe_set_eq] at hb
  exact ⟨(hs a (by simp)).degree, hb⟩

theorem stage_degrees (hG : DegreeBound G d) (hR : R.ncard ≤ d)
    (k : ℕ) (hs : ∀ q ∈ (stagePlan hG hR k).requests f, Fits w q) :
    (∀ j < k, flagDegree G R j ≤ w) ∧ (0 < k → (explored G R k).ncard ≤ w) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih =>
    rw [stagePlan, Query.requests_bind] at hs
    have prev := ih (fun q hq => hs q (List.mem_append_left _ hq))
    have last := layer_degrees (f := f) (w := w)
      (lift_gammaHat hG (stage_gammaHat hG hR k)) ((stagePlan hG hR k).run f)
      (fun q hq => hs q (List.mem_append_right _ hq))
    refine ⟨fun j hj => ?_, fun _ => last.2⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · exact prev.1 j lt
    · exact last.1

theorem layer_within (hf : Compressed f) (hw : 1 ≤ w)
    (hv : Nat.card V ≤ w) (ha : flagDegree G R k ≤ w)
    (h : GammaHat d (liftGroup (stageGroup G R k)))
    (s : Generators (stageGroup G R k)) (hs : s.elems.length ≤ w*w) :
    (∀ q ∈ (layerPlan h s).requests f, Fits w q) ∧
    ((layerPlan h s).run f).elems.length ≤ w*w := by
  let a := endpointRequest h (liftGenerators le_rfl s)
  let b := colorRequest h (f a)
  let c := edgeRequest h (f b)
  have flags : Nat.card (Flag G R k) ≤ w := by rw [flagDegree_eq] at ha; omega
  have pairs : Nat.card ((explored G R k) ⊕ (frontier G R k)) ≤ w := by
    rw [Nat.card_congr (partition G R k), Nat.card_coe_set_eq]
    exact (Set.ncard_le_card _).trans hv
  have new : Nat.card (frontier G R k) ≤ w := by
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_le_card _).trans hv
  have h₁ : Fits w a := by
    refine ⟨ha, ?_, (liftGenerators_length _ _).trans
      (Nat.add_le_add hs (Nat.mul_le_mul flags flags)), fun _ => (bit_le _).trans hw⟩
    change Nat.card (Flag G R k × Flag G R k) ≤ _
    rw [Nat.card_prod]
    exact Nat.mul_le_mul flags flags
  have h₂ : Fits w b := by
    refine ⟨pairs, new.trans (Nat.le_mul_of_pos_right _ hw), ?_, ?_⟩
    · let xs : List (equalGroup (stageGroup G R k)) := (f a).elems
      exact (List.length_map (as := xs) (pairHom (stageGroup G R k)).rangeRestrict).le.trans
        ((hf.reply h₁).trans (Nat.le_add_right _ _))
    · intro y
      exact (Set.ncard_le_card (G.neighborSet y.val)).trans hv
  have h₃ : Fits w c := by
    refine ⟨pairs, ?_, (hf.reply h₂).trans (Nat.le_add_right _ _), fun _ => (bit_le _).trans hw⟩
    change Nat.card ((frontier G R k) × frontier G R k) ≤ _
    rw [Nat.card_prod]
    exact Nat.mul_le_mul new new
  constructor
  · intro q hq
    change q ∈ [a,b,c] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃
  · change ((f c).elems.map _).length ≤ _
    rw [List.length_map]
    exact hf.reply h₃

theorem stage_within (hf : Compressed f) (hw : 2 ≤ w)
    (hv : Nat.card V ≤ w) (hr : R.ncard ≤ 2) (hG : DegreeBound G d) (hR : R.ncard ≤ d)
    (k : ℕ) (ha : ∀ j < k, flagDegree G R j ≤ w) :
    (∀ q ∈ (stagePlan hG hR k).requests f, Fits w q) ∧
    ((stagePlan hG hR k).run f).elems.length ≤ w*w := by
  have hw' : 1 ≤ w := (by decide : 1 ≤ 2).trans hw
  induction k with
  | zero =>
    refine ⟨fun _ h => False.elim (List.not_mem_nil h), ?_⟩
    change (elements (stageGroup G R 0)).length ≤ _
    rw [length_elements]
    exact (initial_size hr).trans (hw.trans (Nat.le_mul_of_pos_right _ hw'))
  | succ k ih =>
    obtain ⟨before, start⟩ := ih (fun j hj => ha j (Nat.lt_succ_of_lt hj))
    have step := layer_within hf hw' hv (ha k k.lt_succ_self)
      (lift_gammaHat hG (stage_gammaHat hG hR k)) _ start
    rw [stagePlan, Query.requests_bind, Query.run_bind]
    exact ⟨fun q hq => (List.mem_append.mp hq).elim (before q) (step.1 q), step.2⟩

end GI.Graph
