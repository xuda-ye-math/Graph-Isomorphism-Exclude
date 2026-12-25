module

public import Isomorphism.First.Quartic.Projection.Service
public import Isomorphism.First.Quartic.Projection.Prepare

@[expose] public section

/-!
# Executing a top projection from its two residual procedures

The early reply is returned after one pop. Both deferred branches see
the exact original question, with all registers of the caller restored.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful GI.Faithful.Ordinary GI.Quartic.Large ShortRead.Second

variable {k : ℕ} {c : Rules} {P : Projections c}

def dispatch (small layers : Program) : Program :=
  .branch (.top 0) (.seq (.op (.pop 0))
    (.branch (.top 0) (.seq (.op (.pop 0)) small) (.seq (.op (.pop 0)) layers)))
    (.op (.pop 0))

theorem pop (s : State) (b : Bool) (w : Bits) :
    RunsTo (.op (.pop 0)) (s.set 0 (b :: w)) (s.set 0 w) 1 := by
  have h := Executes.op (s.set 0 (b :: w)) (.pop 0)
  simp only [Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] at h
  exact h.within

theorem ready (small layers : Program) (s : State) (w : Bits) :
    RunsTo (dispatch small layers) (s.set 0 (false :: w)) (s.set 0 w) 2 :=
  RunsTo.choose_no (by simp [Test.eval]) (pop s false w)

theorem defer (small layers : Program) (s : State) (w : Bits) (b : Bool)
    {z : State} {m : ℕ} (r : RunsTo (if b then small else layers) (s.set 0 w) z m) :
    RunsTo (dispatch small layers) (s.set 0 (true :: b :: w)) z (6+m) := by
  cases b with
  | false =>
    have h := (pop s false w).seq r
    rw [dispatch, show 6+m = 1+(1+1+(1+(1+1+m))) by omega]
    exact RunsTo.choose_yes (by simp [Test.eval]) ((pop s true _).seq
      (RunsTo.choose_no (by simp [Test.eval]) h))
  | true =>
    have h := (pop s true w).seq r
    rw [dispatch, show 6+m = 1+(1+1+(1+(1+1+m))) by omega]
    exact RunsTo.choose_yes (by simp [Test.eval]) ((pop s true _).seq
      (RunsTo.choose_yes (by simp [Test.eval]) h))

def Clean (k : ℕ) (s : State) := ∀ i, (1 ≤ i ∧ i ≤ 25) ∨ 33 + k ≤ i → s.reg i = []

structure Layers (k : ℕ) {c : Rules} (P : Projections c) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : NeedsLayers c.index N t)
    (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    let z := (P d hd).run N t h
    RunsTo code (s.set 0 (project N t)) (s.set 0 (answer t z.1)) (A * (N+2+d+z.2)^b)

structure Exhaustive (k : ℕ) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ d (N : ℕ) (t : TopQuestion d) (s : State), t.measure ≤ N → Clean k s →
    RunsTo code (s.set 0 (project N t)) (s.set 0 (answer t t.exhaustive))
      (A * (N+2+d+t.exhaustiveCharge)^b)

private theorem mono {u v a b l : ℕ} (hv : 0 < v) (hu : u ≤ v) (hb : b ≤ l) :
    a*u^b ≤ a*v^l :=
  Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hu _).trans (Nat.pow_le_pow_right hv hb))

theorem after (E : Exhaustive k) (L : Layers k P)
    (d : ℕ) (hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : SmallIndex c.index N t)
    (s : State) (hs : s.reg 26 = Codec.nat.put d) (hc : Clean k s) :
    let z := (P d hd).remaining N t h
    RunsTo (dispatch E.code L.code) (s.set 0 (choose N t)) (s.set 0 (answer t z.1))
      (6 + (E.A+L.A) * (N+2+d+z.2)^(max E.b L.b)) := by
  dsimp only [Projection.remaining]
  split
  · rename_i r hq
    simp only [choose, hq]
    exact (ready _ _ _ _).mono (by omega)
  · rename_i hq
    simp only [choose, hq]
    by_cases ha : t.affordable
    · simp only [ha, decide_true, dite_true]
      apply defer
      rw [Nat.add_mul]
      exact (E.run d N t s h.1 hc).mono ((mono (by omega) le_rfl
        (le_max_left _ _)).trans (Nat.le_add_right _ _))
    · simp only [ha, decide_false, dite_false]
      apply defer
      rw [Nat.add_mul]
      exact (L.run d hd N t ⟨h,hq,ha⟩ s hs hc).mono ((mono (by omega) le_rfl
        (le_max_right _ _)).trans (Nat.le_add_left _ _))

noncomputable def selector (k : ℕ) : Program := Classical.choose (prepare k)

theorem assemble_code (E : Exhaustive k) (L : Layers k P) :
    ∃ M : TopProgram k P, M.code = .seq (selector k) (dispatch E.code L.code) := by
  obtain ⟨A,b,run⟩ := Classical.choose_spec (prepare k)
  refine ⟨⟨.seq (selector k) (dispatch E.code L.code), 7+A+(E.A+L.A),
    max b (max E.b L.b), ?_⟩, rfl⟩
  intro d hd N t h s hs hc
  have h₁ := run d N t s h.1 hs (fun i hi => hc i (.inr hi))
  have h₂ := after E L d hd N t h s hs hc
  let r := (P d hd).remaining N t h
  let n := N+2+d+(Quick.charge t.left t.right + r.2)
  have hp : 0 < n := by unfold n; omega
  refine (h₁.seq h₂).mono ?_
  change 1 + A*(N+2+d)^b + (6+(E.A+L.A)*(N+2+d+r.2)^(max E.b L.b)) ≤
    (7+A+(E.A+L.A))*n^(max b (max E.b L.b))
  rw [Nat.add_mul (7+A) (E.A+L.A), Nat.add_mul 7 A]
  have hn := Nat.one_le_pow (max b (max E.b L.b)) n hp
  have hu := mono (a := A) hp (show N+2+d ≤ n by unfold n; omega)
    (le_max_left b (max E.b L.b))
  have hv := mono (a := E.A+L.A) hp (show N+2+d+r.2 ≤ n by unfold n; omega)
    (le_max_right b (max E.b L.b))
  omega

theorem assemble (E : Exhaustive k) (L : Layers k P) : Nonempty (TopProgram k P) :=
  ⟨Classical.choose (assemble_code E L)⟩

end GI.RAM.QuarticProjection
