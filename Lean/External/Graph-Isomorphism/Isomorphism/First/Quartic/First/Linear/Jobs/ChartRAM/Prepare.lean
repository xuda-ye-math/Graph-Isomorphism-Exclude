module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Bounds
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Cases

@[expose] public section

/-!
# Chart inputs at the two auxiliary ports

The first port uses the result of the saved probe in its kernel list.
The second uses the orbit presentation of the perfect seed. Both supply
the same row format, with the visible top image in its own degree.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Abelian.Preliminary
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

def Query.ofChart {H Q I : Type} [Group H] [Group Q] [DecidableEq I] {n s : ℕ}
    (C : Cover.Chart H Q I n) (L : C.Layout) (B : List H) (top : Q →* Perm s)
    (measure copies : ℕ) (r : GI.Abelian.Preliminary.Request H) : Query where
  H := H
  Q := Q
  I := I
  n := n
  s := s
  C := C
  L := L
  B := B
  top := top
  measure := measure
  copies := copies
  r := r

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

def principalQuery (L : First R t hd k) (b : L.Saved) (y : L.Chart) :=
  Query.ofChart (L.task.principalDirect L.frame L.equation.source.inside L.equation.live L.exact b)
    (L.task.principalLayout L.frame L.equation.source.inside L.equation.live L.exact b)
    (L.task.principalGenerators L.frame L.equation.source.inside L.equation.live)
    (L.task.top L.frame).range.subtype j.measure (L.task.gamma L.frame).length y

def orbitQuery (z : Orbit.Job R t e hd k) :=
  Query.ofChart z.data.presentation (z.data.task.orbitLayout z.data.frame z.data.seed) z.data.input.gens
    (z.data.task.top z.data.frame).range.subtype j.measure
    (z.data.task.gamma z.data.frame).length z.data.request

theorem principal_word (L : First R t hd k) (b : L.Saved) (y : L.Chart) (hy : L.fits y)
    (h : L.reached (e := e) (.preliminary b y hy)) :
    (packetAt (atFirst L (.preliminary b y hy) h)).word = (principalQuery L b y).word := by
  dsimp only [Query.word,principalQuery,Query.ofChart]
  exact Eq.refl _

theorem orbit_word (z : Orbit.Job R t e hd k) :
    (packetAt (R := R) (t := t) (e := e) (hd := hd) (k := k) (.inl (.inr z))).word =
      (orbitQuery z).word := by
  dsimp only [Query.word,orbitQuery,Query.ofChart]
  exact Eq.refl _

end GI.Quartic.Large.Linear.Jobs.ChartRAM
