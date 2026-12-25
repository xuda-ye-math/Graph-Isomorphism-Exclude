module

public import Isomorphism.First.Caller.Listed.Streams

@[expose] public section

/-!
# Running the packed trials and writing a counted answer stream

The three lifted registers fit above the caller's private frame.
All bits of the borrowed table and all fields of the original
descriptor are restored or consumed when the loop exits.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.ListedBlock

open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Listed GI.Tables

variable {deg k d : ℕ} {r : Rates} (S : Seed) (B : Orbits.Meet (deg+20) k r)

def core := Block.seq (.basic (load deg)) (.seq (outerLoop S B) (.basic (release deg)))

def coreFee (N : ℕ) := (trialFactor S B+200) * N^(trialPower S B+1)

theorem core_price {b p m x y N : ℕ} (hb : b+2 ≤ N) (hp : p ≤ N) (hm : m ≤ N)
    (hx : x ≤ 7*N^9) (hy : y ≤ N^8) :
    1+loadFee b p m x+(1+((trialFee S B N+1)*m+1)+releaseFee b p m y) ≤ coreFee S B N := by
  have hN : 0 < N := by omega
  have he : 9 ≤ trialPower S B+1 := by unfold trialPower; omega
  have hu := Nat.le_self_pow (by omega : trialPower S B+1 ≠ 0) N
  have hv := Nat.pow_le_pow_right hN he
  have hw := Nat.pow_le_pow_right hN (by omega : 8 ≤ trialPower S B+1)
  have hc := Nat.mul_le_mul_left (trialFee S B N) hm
  unfold trialFee at hc
  rw [Nat.mul_assoc _ _ N,← pow_succ] at hc
  rw [loadFee,releaseFee,Nat.add_mul,Nat.one_mul,coreFee,Nat.add_mul,trialFee]
  omega

variable {w : Graph.Payload} {h : GammaHat d w.baseGroup} {hf : w.FaithfulFirst}
    {s : State} (hs : (localPort (deg+12)).prepared d s) (h₀ : s.reg 0 = [])

include hs in
theorem loaded_ready (p m : ℕ) :
    Orbits.Ready w h hf (deg+20) (First.Listed.loaded deg s (Orbits.bits w h hf) p m) := by
  refine ⟨⟨fun i hi => ?_,?_⟩,?_⟩
  · rw [loaded_reg _ (by omega) (by omega) (by omega)]
    exact hs.1 i (by omega)
  · change (First.Listed.loaded _ _ _ _ _).reg 26 = _
    rw [loaded_reg _ (by omega) (by omega) (by omega)]
    exact hs.2
  · simp (disch := omega) only [First.Listed.loaded,State.set_other,State.set_here]

variable (hd : 5 ≤ d) (f : w.FirstReplies h hf r)
    (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))

include hs h₀ hv in
theorem core_run {I : Type} (select : I → List (Tables.Answer w.baseGroup)) (l : List I)
    (hb : s.reg (30+deg) = Orbits.bits w h hf)
    (hc : ∀ i ∈ l, ∀ z ∈ select i, Compact w.p z)
    {N : ℕ} (hl : l.length ≤ N) (hm : ∀ i ∈ l, (select i).length ≤ N)
    (hn : Orbits.cost w h hf f (Tables.Listed.alternatives (fun i => call hd w h hf r (select i)) l)
      ≤ N) :
    let D := fun i => call hd w h hf r (select i)
    LocalRun (Resolve.rawPort k w h hf f) (core S B)
      (s.set 0 (First.Listed.packet (w.firstBase h hf) select l))
      (s.set 0 (results (w.firstBase h hf) (answers f D l)))
      ((Tables.Listed.alternatives D l).requests f) (coreFee S B N) := by
  intro D
  let b := Orbits.bits w h hf
  let x := trials (w.firstBase h hf) select l
  let y := l.flatMap (fun i => Orbits.wire w h hf ((D i).run f))
  let u := First.Listed.loaded deg s b w.p l.length
  have hu : Orbits.Ready w h hf (deg+20) u := loaded_ready hs _ _
  have h₁ : u.reg 0 = [] := (loaded_reg s (by omega) (by omega) (by omega)).trans h₀
  have h₂ : u.reg (31+(deg+20)) = [] :=
    (loaded_reg s (by omega) (by omega) (by omega)).trans (hs.1 _ (.inr (by omega)))
  have hh : First.high (deg+12) s := fun i hi => hs.1 i (.inr hi)
  have init := load_run deg s b w.p l.length hh h₀ (hs.1 1 (.inl (by decide))) hb x
  have steps := outer_run S B hd w h hf f hv u hu h₁ h₂ select l [] hc hm
    (fun i hi => (subcost f D l hi).trans hn)
  have last := release_run deg s b w.p l.length hh h₀ y
  have ht := (Orbits.base_le f _).trans hn
  have hp := Orbits.bits_lower (w := w) (h := h) (hf := hf)
  have ht' : (Orbits.bits w h hf).length+2 ≤ N := by omega
  have hx := stack_bound hl (trials_length ht' select l hc hm)
  have hy := output_bound hl (outputs_length ht' (fun i => (D i).run f) l
    (fun i _ => Tables.Listed.conjunction_compact _ _ _ _ _ _))
  rw [answers_eq,trace]
  exact (LocalRun.after init (steps.before last)).mono
    (core_price S B ht' (by omega : w.p ≤ N) hl hx hy)

end GI.Graph.FirstPlans.Frame.Layers.ListedBlock
