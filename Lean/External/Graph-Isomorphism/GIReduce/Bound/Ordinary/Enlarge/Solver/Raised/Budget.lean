module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Trace

@[expose] public section

/-!
# The three table widths after a change of scope

All matching widths are evaluated at the original packet length.
Local degree rates also reserve four row actions, and the ambient
estimate includes the accumulated top increment.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Raised

open GI.Faithful.Ordinary.Frame.Stage

def width (a : ℕ) (p : Monomial) := (inputPower a).substitute p

def triplePrice (m : Monomial) (f : Monomial → Monomial) :=
  triple (f m) (f (Input.cube m)) (f (Input.cube (Input.cube m)))

def rates (a : ℕ) (p : Monomial) (e : ℕ) (r : Tables.Rates) : Rules where
  prices := ⟨⟨0,0⟩,⟨0,0⟩,triplePrice (width a p) (Matching.bits r)⟩
  ambient := ambient p (reserve a) e
  base := (copies a).plus (triplePrice (width a p) (Matching.base r))
  index := e

structure Budget (a : ℕ) (p : Monomial) (e : ℕ)
    (r : Tables.Rates) (c : Rules) (j : Internal d) : Prop where
  support : Matching.Support c r (width a p) j
  more : Matching.Support c r (Input.cube (width a p)) j
  further : Matching.Support c r (Input.cube (Input.cube (width a p))) j
  room : (ambient p (reserve a) e).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) ≤
    c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)
  capacity : (copies a).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) +
      (triplePrice (width a p) (Matching.base r)).eval (Scales.mk d).P
        (Nat.clog 2 j.measure+1) ≤ c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)
  index : e ≤ c.index

theorem budget (a : ℕ) (p : Monomial) (e : ℕ) (r : Tables.Rates) (j : Internal d) :
    Budget a p e r (rates a p e r) j := by
  let f := Matching.bits r
  let g := Matching.base r
  let x := width a p
  let y := Input.cube x
  let z := Input.cube y
  have hx := triple_le (f x) (f y) (f z) (Scales.mk d).P_pos
    ((by decide : 2 ≤ 16).trans j.min_measure)
  have hy := triple_le (g x) (g y) (g z) (Scales.mk d).P_pos (Frame.log_pos j)
  have hc := Monomial.plus_eval (copies a) (triplePrice x g) (Scales.mk d).P_pos (Frame.log_pos j)
  have hb := hy.trans ((Nat.le_add_left _ _).trans hc)
  exact ⟨⟨(Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hx),
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hb)⟩,
    ⟨(Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hx),
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hb)⟩,
    ⟨(Nat.le_add_left _ _).trans hx,(Nat.le_add_left _ _).trans hb⟩,le_rfl,hc,le_rfl⟩

theorem Budget.widen {C : Rules} (U : Budget a p e r c j) (hc : RulesWithin j c C) :
    Budget a p e r C j :=
  ⟨⟨U.support.bits.trans hc.bits,U.support.degree.trans hc.base⟩,
    ⟨U.more.bits.trans hc.bits,U.more.degree.trans hc.base⟩,
    ⟨U.further.bits.trans hc.bits,U.further.degree.trans hc.base⟩,
    U.room.trans hc.ambient,U.capacity.trans hc.base,U.index.trans hc.index⟩

end Raised

end GI.Faithful.Ordinary.Frame
