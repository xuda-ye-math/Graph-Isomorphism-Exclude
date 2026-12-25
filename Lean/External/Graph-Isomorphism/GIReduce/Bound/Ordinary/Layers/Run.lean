module

public import GIReduce.Bound.Ordinary.Layers.Path

@[expose] public section

/-!
# Returning across one run of affordable and solvable layers

Visit counts are local to the run. A separate charge covers the
initial search, including when the terminal packet is too large
to continue. Both have the same uniform upper bound.
-/

namespace GI.Faithful.Ordinary.Layers

open GI.Bound GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {B : Slice (j.single hd).J} (p : Run F hd B) (e : ℕ) (z : (j.single hd).Pairs)

def back :=
  let t := j.single hd
  let y := t.carry p ⟨z.answer,0⟩
  (y,t.stairFee p e y.visits)

theorem back_valid (hz : (j.single hd).Valid p.last z) :
    (j.single hd).Valid B (back p e z).1 := by
  let t := j.single hd
  let y : t.Profile t.affineRate p.last := ⟨⟨⟨z.answer,0⟩,hz⟩,fun _ => 0,Nat.zero_le _⟩
  change t.Valid B (t.carry p y.result.data)
  rw [t.carry_exact]
  exact (t.checked p y).result.exact

theorem back_short (hz : (j.single hd).ShortList z) :
    (j.single hd).ShortList (back p e z).1 :=
  fun _ h => (j.single hd).carry_length p ⟨z.answer,0⟩ hz h

def backPrice (e : ℕ) := (Layer.charge (TopQuestion.actionRate e)).substitute ⟨0,13⟩

theorem run_price {visits : ℕ}
    (h : visits ≤ p.levels * 2^(6*(j.single hd).q)) :
    (j.single hd).stairFee p e visits ≤ (backPrice e).eval (Scales.mk d).F j.measure := by
  rw [backPrice,Monomial.substitute_eval,
    show (Monomial.mk 0 13).eval (Scales.mk d).F j.measure = j.measure^13 by simp [Monomial.eval]]
  exact ((j.single hd).stair_price p e h).trans (Monomial.mono_size _ _ (j.single_size hd))

theorem back_price :
    (back p e z).2 ≤ (backPrice e).eval (Scales.mk d).F j.measure :=
  run_price p e (((j.single hd).carry_visits p ⟨z.answer,0⟩).trans (Nat.zero_add _).le)

end GI.Faithful.Ordinary.Layers
