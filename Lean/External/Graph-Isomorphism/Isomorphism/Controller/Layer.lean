module

public import Isomorphism.Controller.Calls

@[expose] public section

/-!
# Width bounds for a layer with different generators

The dimensions and colors of all three questions are independent of
the supplied lists. At a fixed admissible width a compressed answer
uses one square of that width. The next lift has a further square
available for the transpositions of flags.
-/

noncomputable section

namespace GI.Graph

variable {d w k : ℕ} {V : Type} [Finite V]
  {G : SimpleGraph V} {R : Set V} {K : Subgroup (Equiv.Perm (explored G R k))}
  {f g : StringSolver d}

private theorem lift_width {h : GammaHat d (liftGroup K)}
    (hle : K ≤ stageGroup G R k) (s t : Generators K)
    (hs : Fits w (endpointRequest h (liftGenerators hle s)))
    (ht : t.elems.length ≤ w*w ∨ t = s) :
    Fits w (endpointRequest h (liftGenerators hle t)) := by
  rcases ht with ht | rfl
  · have hf : Nat.card (Flag G R k) ≤ w := by
      have hk : Nat.card ((explored G R k) ⊕ Flag G R k) ≤ w := hs.degree
      rw [Nat.card_sum] at hk
      exact (Nat.le_add_left _ _).trans hk
    exact ⟨hs.degree, hs.positions, (liftGenerators_length hle t).trans
      (Nat.add_le_add ht (Nat.mul_le_mul hf hf)), hs.color⟩
  · exact hs

/-- Transfer the width to one evaluation of the same geometric layer. -/
theorem layer_replay (hg : Compressed g)
    (h : GammaHat d (liftGroup (stageGroup G R k))) (s t : Generators (stageGroup G R k))
    (hs : ∀ q ∈ (layerPlan h s).requests f, Fits w q)
    (ht : t.elems.length ≤ w*w ∨ t = s) :
    (∀ q ∈ (layerPlan h t).requests g, Fits w q) ∧
      ((layerPlan h t).run g).elems.length ≤ w*w := by
  let a := endpointRequest h (liftGenerators le_rfl s)
  let b := colorRequest h (f a)
  let c := edgeRequest h (f b)
  let u := endpointRequest h (liftGenerators le_rfl t)
  let v := colorRequest h (g u)
  let z := edgeRequest h (g v)
  change ∀ q ∈ [a,b,c], Fits w q at hs
  have hu : Fits w u := lift_width le_rfl s t (hs a (by simp)) ht
  have hb := hs b (by simp)
  have hv : Fits w v := by
    refine ⟨hb.degree, hb.positions, ?_, hb.color⟩
    let xs : List (equalGroup (stageGroup G R k)) := (g u).elems
    exact (List.length_map (as := xs) (pairHom (stageGroup G R k)).rangeRestrict).le.trans
      ((hg.reply hu).trans (Nat.le_add_right _ _))
  have hc := hs c (by simp)
  have hz : Fits w z :=
    ⟨hc.degree, hc.positions, (hg.reply hv).trans (Nat.le_add_right _ _), hc.color⟩
  constructor
  · intro q hq
    change q ∈ [u,v,z] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hz
  · change ((g z).elems.map _).length ≤ _
    rw [List.length_map]
    exact hg.reply hz

theorem stage_replay (hg : Compressed g) (hG : DegreeBound G d) (hR : R.ncard ≤ d)
    (k : ℕ) (hs : ∀ q ∈ (stagePlan hG hR k).requests f, Fits w q) :
    (∀ q ∈ (stagePlan hG hR k).requests g, Fits w q) ∧
      (((stagePlan hG hR k).run g).elems.length ≤ w*w ∨
        (stagePlan hG hR k).run g = (stagePlan hG hR k).run f) := by
  induction k with
  | zero => exact ⟨fun _ h => False.elim (List.not_mem_nil h), .inr rfl⟩
  | succ k ih =>
    rw [stagePlan, Query.requests_bind] at hs
    obtain ⟨prefixFits, startFits⟩ := ih (fun q hq => hs q (List.mem_append_left _ hq))
    have step := layer_replay (w := w) (f := f) hg
      (lift_gammaHat hG (stage_gammaHat hG hR k))
      ((stagePlan hG hR k).run f) ((stagePlan hG hR k).run g)
      (fun q hq => hs q (List.mem_append_right _ hq)) startFits
    rw [stagePlan, Query.requests_bind, Query.run_bind]
    exact ⟨fun q hq => (List.mem_append.mp hq).elim (prefixFits q) (step.1 q), .inl step.2⟩

theorem stage_dominated (f : StringSolver d) (hg : Compressed g)
    (hG : DegreeBound G d) (hR : R.ncard ≤ d) (k : ℕ) :
    Dominated ((stagePlan hG hR k).requests g) ((stagePlan hG hR k).requests f) :=
  ⟨by rw [stagePlan_count, stagePlan_count], fun _ h => (stage_replay hg hG hR k h).1⟩

end GI.Graph
