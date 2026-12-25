module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Vector
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Cases

@[expose] public section

/-!
# The vector packet at each source

The covering action, top action, support and ordered contractions are
the ones carried by the actual question. No auxiliary bit distinguishes
whether a packet came from a comparison, a probe or a recursive call.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

def Transport.Query.ofVector {d p u w v : ℕ} [Fact p.Prime]
    {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : GI.Vector.Homogeneous.Relative N u w v)
    (measure : ℕ) (x y : N.V) : Jobs.Transport.Query where
  d := d
  p := p
  P := P
  N := N
  u := u
  w := w
  v := v
  A := A
  measure := measure
  x := x
  y := y

namespace Visible

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

def comparison (L : First R t hd k) (a : L.Label) (x y : L.Vector a) :=
  Jobs.Transport.Query.ofVector (L.task.comparisonFrame L.frame a)
    (L.task.comparisonInput L.frame L.equation.source.inside L.equation.live L.exact a)
    j.measure x y

def probe (L : First R t hd k) (a : L.Label) :=
  let one := (1 : (GI.Abelian.Types.component a).operators)
  Jobs.Transport.Query.ofVector (L.task.probeFrame L.frame a)
    (L.task.kernelInput L.frame L.equation.source.inside L.equation.live a)
    j.measure one one

def recursive (a : GI.Faithful.Ordinary.Frame.Quartic.Child R t e) :=
  Jobs.Transport.Query.ofVector a.frame a.problem j.measure a.pair.source a.pair.target

theorem recursive_live (a : GI.Faithful.Ordinary.Frame.Quartic.Child R t e) : ¬(recursive a).trivial :=
  not_or.mpr ⟨a.pair.left,a.pair.right⟩

theorem comparison_word (L : First R t hd k) (a : L.Label) (x y : L.Vector a)
    (h : L.reached (e := e) (.compare a x y)) :
    (packetAt (atFirst L (.compare a x y) h)).word = (comparison L a x y).word := rfl

theorem probe_word (L : First R t hd k) (a : L.Label)
    (h : L.reached (e := e) (.probe a)) :
    (packetAt (atFirst L (.probe a) h)).word = (probe L a).word := rfl

theorem recursive_word (a : GI.Faithful.Ordinary.Frame.Quartic.Child R t e) :
    (packetAt (R := R) (t := t) (e := e) (hd := hd) (k := k) (.inr (.inl a))).word =
      (recursive a).word := rfl

end Visible
end GI.Quartic.Large.Linear.Jobs
