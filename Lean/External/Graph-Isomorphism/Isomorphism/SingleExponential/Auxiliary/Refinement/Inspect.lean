module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Compare

@[expose] public section

/-!
# Two radical tests and one comparison at a time

The tests take place in the readout ring. They are repeated after
a change of side since a smaller algebra need not be semisimple.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.SingleExponential.Model GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Refinement

namespace Reduction

open RefinementRAM

namespace Arena

variable {w : Site} {t : w.Prepared} {r : t.Ready} {P : Prop} {c : ℕ}
    (a : Arena t r P) (s : a.States)
variable (d : Displayed w.x) (S : SmallTable.Solver) (hc : 2 ≤ c) (E : Engine c)

abbrev rightFails := s.link.right.fails s.a a.B.residue (Double.Base.prime w.j.p)

abbrev leftFails := s.link.left.fails s.b a.B.residue (Double.Base.prime w.j.p)

abbrev rightClear (h : ¬ a.rightFails s) :=
  s.link.right.clear s.a a.B.residue (Double.Base.prime w.j.p) h

abbrev leftClear (h : ¬ a.leftFails s) :=
  s.link.left.clear s.b a.B.residue (Double.Base.prime w.j.p) h

open scoped Classical in
def inspect : a.Step s c :=
  if u : a.rightFails s then .finish (.stop (.inr (a.cut (s.rightCut u.choose)).result))
  else if v : a.leftFails s then .finish (.stop (.inr (a.cut (s.leftCut v.choose)).result))
  else a.compare s d S hc E (a.rightClear s u) (a.leftClear s v)

theorem exitRight (u : a.rightFails s) :
    a.inspect s d S hc E = .finish (.stop (.inr (a.cut (s.rightCut u.choose)).result)) := by
  unfold inspect
  exact dite_eq_left u

theorem exitLeft (u : ¬ a.rightFails s) (v : a.leftFails s) :
    a.inspect s d S hc E = .finish (.stop (.inr (a.cut (s.leftCut v.choose)).result)) := by
  unfold inspect
  exact (dite_eq_right u).trans (dite_eq_left v)

theorem ready (u : ¬ a.rightFails s) (v : ¬ a.leftFails s) :
    a.inspect s d S hc E = a.compare s d S hc E (a.rightClear s u) (a.leftClear s v) := by
  unfold inspect
  exact (dite_eq_right u).trans (dite_eq_right v)

def driver : Driver a.weight (Trial (t.Decision r c) P) :=
  fun y => a.inspect y d S hc E

def solve := (a.driver d S hc E).answer s

end Arena
end Reduction

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
