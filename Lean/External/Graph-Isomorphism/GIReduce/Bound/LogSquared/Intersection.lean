module

public import GIReduce.Bound.LogSquared.Whole

@[expose] public section

/-!
# The concrete terminal and whole-cover passes

The exponents are fixed before choosing a degree or an input. Both
invocations of the exact dialogue use the same structural estimates.
-/

namespace GI.LogSquared.Exact
open GI.Bound GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Exact (parameters perform wholeTop)

variable {d a b m u i l : ℕ} {c : Rules}
    (hd : 5 ≤ d) (A : Ordinary.Exact.Solver c d) (e : ℕ)
    (S : Project d c.index)

def passes : Enumeration.Passes (parameters c e ⟨i,l⟩) d where
  cut x hs := perform hd A e _ (terminal hd x hs) hs.le
  whole j := Project.reduce hd S j (wholeTop hd A e _)

theorem correct (ha : A.Correct) (hs : S.Correct) :
    (passes (i := i) (l := l) hd A e S).Correct where
  cut _ _ f := Quartic.Exact.perform_correct hd A e _ _ _ f ha
  whole j f := Project.correct (p := parameters c e ⟨i,l⟩) hd S j f (wholeTop hd A e ⟨i,l⟩) (Quartic.Exact.whole_correct hd A e _ ha) hs

theorem priced (h : Priced A a b m u) (hs : S.Correct) (hp : S.Priced i l) :
    Pass.Priced (passes (i := i) (l := l) hd A e S)
      (cutA c a b e) (cutB c b m e) (2*m) (2*u)
      (wholeA c a m i l e) (wholeB c b m l e) m where
  cut x hx hl f := by
    obtain ⟨hw,hc⟩ := initial hd A e ⟨i,l⟩ h (terminal hd x hx) hl hx.le f
    exact ⟨hw,hc,first_shape hd A e _ h _ (terminal_sharp hd hx) hl hx.le f⟩
  whole j hj f := whole_price hd A e _ S j f h hs hp hj

def params (c : Rules) (e i l : ℕ) := parameters c e ⟨i,l⟩

def arity (m u : ℕ) := 2*m+2*u*m

def timeA (c : Rules) (a b m i l e fee : ℕ) :=
  Pass.workA (params c e i l) (cutA c a b e) (wholeA c a m i l e) (wholeB c b m l e)+fee

def timeB (c : Rules) (b m u i l e : ℕ) :=
  Pass.workB (params c e i l) (cutB c b m e) (2*m) (wholeB c b m l e)+arity m u+1+1+
    4*(2*arity m u)

theorem intersection (ha : A.Correct) (h : Priced A a b m u)
    (hs : S.Correct) (hp : S.Priced i l)
    (D : Direct (cutoff (params c e i l).domains)) (x : Faithful.Input d) :
    let T := passes (i := i) (l := l) hd A e S
    let r := ((Pass.join T hd).driver D (by omega)).solve x
    x.Good r.answer ∧ (r.answer = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
    r.tree.degree = x.degree ∧ r.tree.Branches (frame d).sc.P 0 (arity m u) ∧
    r.tree.cost ≤ LogSquaredBudget (timeA c a b m i l e D.fee)
      (timeB c b m u i l e) x.degree d := by
  let T := passes (i := i) (l := l) hd A e S
  obtain ⟨good,tree,cost⟩ := Pass.closed T hd (priced hd A e S h hs hp)
    (correct hd A e S ha hs) D x
  exact ⟨good,x.none_iff _ good,((Pass.join T hd).driver D (by omega)).degree_eq x,tree,cost⟩

end GI.LogSquared.Exact
