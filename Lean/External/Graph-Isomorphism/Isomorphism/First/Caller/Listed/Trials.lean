module

public import Isomorphism.First.Caller.Listed.Price

@[expose] public section

/-!
# Visiting every listed lift in order

Each visit removes one framed conjunction, initializes a fresh
accumulator and appends the resulting optional coset. The loop keeps
both successful and failed answers. Its log concatenates exactly
the trial logs, including repeated visits.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.ListedBlock

open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Listed GI.Tables

variable {deg k d : ℕ} {r : Rates} (S : Seed) (B : Orbits.Meet deg k r)
    (hd : 5 ≤ d) (w : Graph.Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (f : w.FirstReplies h hf r) (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))
    (s : State) (hs : Orbits.Ready w h hf deg s) (h₀ : s.reg 0 = []) (ha : s.reg (31+deg) = [])

def body := Block.seq (.seq (.basic (.seq (fetch deg) (reset S deg))) (loop B)) (.basic (store deg))

def outerLoop := Block.loop (.nonempty (32+deg)) (body S B)

abbrev call (r : Rates) (zs : List (Tables.Answer w.baseGroup)) :=
  Tables.Listed.conjunction (w.firstBase h hf) r (w.firstTable h hf)
    ((by decide : 1 ≤ 5).trans hd) zs

include hv hs h₀ ha in
theorem visit (zs : List (Tables.Answer w.baseGroup)) (hc : ∀ z ∈ zs, Compact w.p z)
    (xs ys : Bits) {N : ℕ} (hm : zs.length ≤ N)
    (hn : Orbits.cost w h hf f (call hd w h hf r zs) ≤ N) :
    let D := call hd w h hf r zs
    LocalRun (Resolve.rawPort k w h hf f) (body S B)
      (First.Listed.bank deg s (Driver.frame (bundle (w.firstBase h hf) zs) ++ xs) ys)
      (First.Listed.bank deg s xs (ys ++ Orbits.wire w h hf (D.run f)))
      (D.requests f) (trialFee S B N) := by
  intro D
  let u := First.Listed.bank deg s xs ys
  have prep := begin_run S hs h₀ ha (bundle (w.firstBase h hf) zs) xs ys
  have hr := loop_run B hd w h hf f hv u (bank_ready hs _ _) zs hc hn
  have e : active deg u [] (Orbits.wire w h hf (D.run f)) =
      u.set 0 (Orbits.wire w h hf (D.run f)) := by
    rw [active,State.set_eq _ (show u.reg (31+deg) = [] by
      simp (disch := omega) only [u,First.Listed.bank,State.set_other,ha])]
  dsimp only at hr
  erw [e] at hr
  have full := (LocalRun.after prep hr).before
    (store_run deg s h₀ xs ys (Orbits.wire w h hf (D.run f)))
  have hb := (Orbits.base_le f D).trans hn
  have ht : (Orbits.bits w h hf).length+2 ≤ N := by omega
  have hz : Compact w.p (D.run f) := Tables.Listed.conjunction_compact _ _ _ _ _ _
  exact full.mono (trial_price S B ht hm (bundle_size ht zs hc)
    (Orbits.wire_size ht (D.run f) hz))

variable {I : Type} (select : I → List (Tables.Answer w.baseGroup))

include hv hs h₀ ha in
theorem outer_run (l : List I) (ys : Bits) {N : ℕ}
    (hc : ∀ i ∈ l, ∀ z ∈ select i, Compact w.p z) (hm : ∀ i ∈ l, (select i).length ≤ N)
    (hn : ∀ i ∈ l, Orbits.cost w h hf f (call hd w h hf r (select i)) ≤ N) :
    let D := fun i => call hd w h hf r (select i)
    LocalRun (Resolve.rawPort k w h hf f) (outerLoop S B)
      (First.Listed.bank deg s (trials (w.firstBase h hf) select l) ys)
      (First.Listed.bank deg s [] (ys ++ l.flatMap (fun i => Orbits.wire w h hf ((D i).run f))))
      (l.flatMap (fun i => (D i).requests f)) ((trialFee S B N+1)*l.length+1) := by
  induction l generalizing ys with
  | nil =>
    simp only [trials,List.flatMap_nil,List.append_nil,List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact LocalRun.stop (by simp (disch := omega) [Test.eval,First.Listed.bank])
  | cons i l ih =>
    rw [List.forall_mem_cons] at hc hm hn
    let x := bundle (w.firstBase h hf) (select i)
    let tail := trials (w.firstBase h hf) select l
    let y := Orbits.wire w h hf ((call hd w h hf r (select i)).run f)
    have a := visit S B hd w h hf f hv s hs h₀ ha (select i) hc.1 tail ys hm.1 hn.1
    have b := ih (ys ++ y) hc.2 hm.2 hn.2
    have hr := LocalRun.step (bank_test deg s x tail ys) a b
    rw [List.append_assoc] at hr
    dsimp only
    rw [List.flatMap_cons,List.flatMap_cons,List.length_cons,Nat.mul_succ]
    exact hr.mono (by omega)

end GI.Graph.FirstPlans.Frame.Layers.ListedBlock
