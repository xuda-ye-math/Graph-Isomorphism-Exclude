module

public import GIE.Factors.Small
public import GIE.Factors.Cutoff
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Recognize

@[expose] public section

/-! # Natural letters from the recognized alternating factor -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.FiniteAlgebra.Transport GIE.Labels GI.LogSquared
open GI.LogSquared.QuotientChief GIE.Machine
open scoped Classical

open GI.RAM.First.Affine.Chart Equiv
open GIE.Tuples (Tuple rename)

variable {q : Gap} {u k : ℕ}
open GI.Tables.Label GI.Tables.Label.Columns
open GI.Tables GI.Tables.Fixed.Joint GI.RAM.First.Direct.Coordinate
variable {a : ℕ}

open GI.RAM.First

structure Large (a : ℕ) where
  q : Gap
  h : ¬ q.comm
  bound : GI.Simple.ExceptionalOrder.{0} q.b a
  high : ¬ below h a

namespace Large
variable (x : Large a)

theorem hd : 5 ≤ x.q.b := high_degree (a := a) x.h x.high

abbrev W := seed x.h
abbrev letterData := Direct.natural x.W x.hd x.bound x.high
abbrev v := x.letterData.v
abbrev size := power x.h
theorem hv : 7 ≤ x.v := x.letterData.large
theorem small : x.v ≤ x.q.b := (Direct.frame x.W x.hd x.bound x.high).z.size.2
abbrev T := Decode.Alt x.v
abbrev atlas : Chart x.q x.size x.T := x.letterData.coordinates
abbrev letters := natural x.hv
abbrev iso : x.W.T ≃* x.T := (Direct.frame x.W x.hd x.bound x.high).z.recognize
abbrev rule := Direct.Coordinate.letterRule x.W x.hd x.bound x.high

local instance simple : IsSimpleGroup x.T := alternatingGroup.isSimpleGroup x.letterData.enough
local instance perfect : Group.IsPerfect x.T := GI.Alternating.perfect x.letterData.enough

def action := Chart.points x.atlas x.letters
def test := Chart.detector x.atlas x.letters (pos x.h)
def trials := Chart.probe x.atlas x.letters

theorem realizes_letters :
    Realizes x.W x.rule (x.action.comap (sectionOf x.h).acting.subtype) :=
  realizes x.h x.atlas x.letters x.iso (Affine.Chart.Transport.split_iso_insert x.W x.iso)
    x.rule (fun _ _ => rfl)

theorem complete (g : x.test.agrees) (t : ¬ hit x.trials) : x.q.split :=
  Chart.natural_split x.hv x.atlas x.small (hr := pos x.h) g t

end Large

end GIE.Descent.Gap
