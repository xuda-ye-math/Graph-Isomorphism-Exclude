module

public import Isomorphism.SingleExponential.Projection.Chief.Call

@[expose] public section

/-!
# The perfect step of the inflation machine

The code and coefficient are independent of the promised index bound.
That bound enters only in the final exponent of the packet capacity.
The run theorem applies to every perfect interval, including intervals
where the plan might have selected a different algorithm.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.SingleExponential.Chief

open GI.Faithful GI.Faithful.Layer First
open GI.SingleExponential.Inflation (capacity chief)

open GI.RAM.QuarticProjection.SingleExponential.Inflation (ShortAt payload ChiefProgram)

structure Machine (k e : ℕ) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ (x : Case) (s : State) (m : ℕ), s.reg 26 = parameter x → Clean k s → Room x e m →
    RunsTo code (s.set 0 x.input) (s.set 0 (x.output e)) (C*m^b)

def machine (k e : ℕ) : Machine k e := Classical.choice (by
  obtain ⟨p,A,b,r⟩ := prepare k
  obtain ⟨q,D,c,v⟩ := release k e
  let f := max b (max power c)
  refine ⟨⟨.seq p (.seq (invoke k) q), 2+A+price k+D, f, ?_⟩⟩
  intro x s m hd hc h
  have a := (r x s e m hd hc h).mono (Cap.scale le_rfl h.positive (show b ≤ f from le_max_left _ _))
  have y := (call k e x s m hc h).mono (Cap.scale le_rfl h.positive
    (show power ≤ f by unfold f; omega))
  have z := (v x s m hc h).mono (Cap.scale le_rfl h.positive
    (show c ≤ f by unfold f; omega))
  refine (a.seq (y.seq z)).mono ?_
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have ho := Nat.one_le_pow f m h.positive
  omega)

theorem run (main : GI.CFSG.Factors) (k e : ℕ) {i d N : ℕ} (hd : 5 ≤ d) (t : TopQuestion d)
    (h : SmallIndex i N t) (he : t.J.cyclicLifts = []) {B U : Slice t.J}
    (w : PerfectStep B U) (z : t.AtSlice U) (hz : ShortAt z)
    (s : State) (hp : s.reg 26 = Codec.nat.put d) (hs : Clean k s) :
    RunsTo (machine k e).code (s.set 0 (payload N t B U z))
      (s.set 0 (Cyclic.pairs t (chief main hd N e w z).data))
      ((machine k e).C * (capacity d i N)^(exponent i e * (machine k e).b)) := by
  let x : Case := ⟨d,hd,main,N,t,B,U,w,z⟩
  rw [Nat.pow_mul]
  exact (machine k e).run x s _ hp hs (room x i e h he hz)

def program (main : GI.CFSG.Factors) (k i e : ℕ) : ChiefProgram main k i e where
  code := (machine k e).code
  C := (machine k e).C
  b := exponent i e * (machine k e).b
  run _ hd _ t h he _ _ _ _ w z hz s hp hs := run main k e hd t h he w z hz s hp hs

end GI.RAM.QuarticProjection.SingleExponential.Chief
