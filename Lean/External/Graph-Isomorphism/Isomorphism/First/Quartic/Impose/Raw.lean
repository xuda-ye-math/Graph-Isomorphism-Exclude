module

public import Isomorphism.First.Caller.Listed.Core
public import Isomorphism.First.Quartic.Tables.Stack
public import GIMachine.First.Quartic.Impose.Frame

@[expose] public section

/-!
# Row-major execution on the unpadded table

The two header fields count the faithful degree and the side length.
The loop itself runs once per cell. In particular it records all
requests, including repeated and unsuccessful requests, in order.
-/

namespace GI.Quartic.Table.Lower.ImposeBlock

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Listed GI.RAM.First.Quartic.Impose GI.Tables
open ListedBlock

variable {deg k d : ℕ} {r : Rates} (S : Seed) (B : Orbits.Meet (deg+20) k r)
    {w : Graph.Payload} {h : GammaHat d w.baseGroup} {hf : w.FaithfulFirst}
    {s : State} (hs : (localPort (deg+15)).prepared d s) (h₀ : s.reg 0 = [])

include hs in
private theorem ready (p m : ℕ) :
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
theorem raw {I : Type} (select : I → List (Tables.Answer w.baseGroup)) (l : List I)
    {m : ℕ} (hm : m ≤ l.length)
    (hb : s.reg (30+deg) = Orbits.bits w h hf)
    (hc : ∀ i ∈ l, ∀ z ∈ select i, Compact w.p z)
    {N : ℕ} (ht : (Orbits.bits w h hf).length+2 ≤ N)
    (hl : l.length ≤ N) (hz : ∀ i ∈ l, (select i).length ≤ N)
    (hn : ∀ i ∈ l, Orbits.cost w h hf f (ListedBlock.call hd w h hf r (select i)) ≤ N) :
    let D := fun i => ListedBlock.call hd w h hf r (select i)
    let x := trials (w.firstBase h hf) select l
    let y := l.flatMap (fun i => Orbits.wire w h hf ((D i).run f))
    LocalRun (Resolve.rawPort k w h hf f) (core S B)
      (s.set 0 (Codec.nat.put w.p ++ (Codec.nat.put m ++ x)))
      (s.set 0 (Codec.nat.put w.p ++ (Codec.nat.put m ++ y)))
      (l.flatMap (fun i => (D i).requests f)) (coreFee S B N) ∧ y.length ≤ N^8 := by
  intro D x y
  let b := Orbits.bits w h hf
  let u := First.Listed.loaded deg s b w.p m
  have hu : Orbits.Ready w h hf (deg+20) u := ready hs _ _
  have h₁ : u.reg 0 = [] := (loaded_reg s (by omega) (by omega) (by omega)).trans h₀
  have h₂ : u.reg (31+(deg+20)) = [] :=
    (loaded_reg s (by omega) (by omega) (by omega)).trans (hs.1 _ (.inr (by omega)))
  have hh : First.high (deg+18) s := fun i hi => hs.1 i (.inr (by omega))
  have init := load_frame deg s b w.p m hh h₀ (hs.1 1 (.inl (by decide))) hb x
  have steps := outer_run S B hd w h hf f hv u hu h₁ h₂ select l [] hc hz hn
  have last := release_frame deg s b w.p m hh h₀ y
  have hp := Orbits.bits_lower (w := w) (h := h) (hf := hf)
  have hx := stack_bound hl (trials_length ht select l hc hz)
  have hy := output_bound hl (outputs_length ht (fun i => (D i).run f) l
    (fun i _ => Tables.Listed.conjunction_compact _ _ _ _ _ _))
  refine ⟨(LocalRun.after init (steps.before last)).mono ?_,hy⟩
  apply le_trans _ (core_price S B ht (by omega : w.p ≤ N) hl hx hy)
  unfold loadFee releaseFee b x y
  omega

end GI.Quartic.Table.Lower.ImposeBlock
