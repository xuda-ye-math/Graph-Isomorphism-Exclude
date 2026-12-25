module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Principal

@[expose] public section

/-!
# A common address for the three principal children

The exactness and scope certificates come from the equation itself.
The separate path ends at the requested child. This distinction keeps
a temporary copy out of the recursive task count.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
  {hd : 5 ≤ d}

structure Linear (R : Frame j) (t : Raised.Plan) (hd : 5 ≤ d) (k : ℕ) where
  base : Internal d
  frame : Frame base
  exact : frame.Exact
  scope : R.Raised frame (OrbitSolver.domain t) t.depth
  equation : frame.Equation hd k
  inside : equation.Inside

namespace Linear

variable (L : Linear R t hd k)

abbrev task := L.equation.source.request.task

abbrev Chart := L.task.PrincipalRequest L.frame L.equation.source.inside L.equation.live

abbrev Saved := Tables.Answer (L.task.Γ L.frame)

abbrev fits := L.task.LinearFits L.frame L.equation.source.inside L.equation.live

abbrev Label := L.task.Label L.frame

abbrev Vector (a : L.Label) := GI.FiniteAlgebra.Solvable.part a

abbrev reached (w : Question L.equation) := Mixed.Reached R e w.state

def child (w : Question L.equation) (h : L.reached (e := e) w) :
    Tracked R (OrbitSolver.domain t) t.depth e hd k :=
  ⟨⟨L.base,L.frame,L.exact,L.scope,L.equation,L.inside,w⟩,h⟩

abbrev Response (w : Question L.equation) (h : L.reached (e := e) w) :=
  Mixed.Respond R t e (Quartic.jobs R t e hd k) (.inr (.inl (L.child w h)))

abbrev Action (w : Question L.equation) (h : L.reached (e := e) w) :=
  LinearAction (t := t) (L.child w h)

abbrev Compare (e : ℕ) :=
  ∀ (a : L.Label) (x y : L.Vector a) (h : L.reached (e := e) (.compare a x y)),
    L.Action (.compare a x y) h

abbrev Probe (e : ℕ) :=
  ∀ (a : L.Label) (h : L.reached (e := e) (.probe a)), L.Action (.probe a) h

abbrev Preliminary (e : ℕ) :=
  ∀ (b : L.Saved) (y : L.Chart) (hy : L.fits y)
    (h : L.reached (e := e) (.preliminary b y hy)), L.Action (.preliminary b y hy) h

def dispatch
    (compare : ∀ L : Linear R t hd k, L.Compare e)
    (probe : ∀ L : Linear R t hd k, L.Probe e)
    (preliminary : ∀ L : Linear R t hd k, L.Preliminary e)
    (z : (LinearSolver.jobs R t e hd k).Job) : LinearAction (t := t) z := by
  obtain ⟨⟨u,F,he,scope,x,hx,w⟩,h⟩ := z
  let A : Linear R t hd k := ⟨u,F,he,scope,x,hx⟩
  cases w with
  | compare a s y => exact compare A a s y h
  | probe a => exact probe A a h
  | preliminary b y hy => exact preliminary A b y hy h

end Linear

end GI.Faithful.Ordinary.Frame.Quartic
