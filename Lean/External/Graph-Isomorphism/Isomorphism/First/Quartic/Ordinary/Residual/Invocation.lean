module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import GIReduce.Bound.Height.Initial.Scale
public import Isomorphism.First.Quartic.Ordinary.Residual.Model
public import Isomorphism.First.Quartic.Ordinary.Residual.Reach
public import Isomorphism.First.Quartic.Ordinary.Regular.Layers
public import Isomorphism.First.Quartic.First.Linear.Jobs.Compile

@[expose] public section

/-!
# One invocation of the installed transport services

The ordinary and auxiliary sides share a root, a short-answer oracle
and the same mathematical program. In particular the log at either
side uses the actual child continuations of this program.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Quartic.Large.Linear

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan}

abbrev Roots (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) :=
  ∀ {j : Internal d} (R : Frame j), R.Exact → 0 < R.taskMass →
    Inputs R t e hd k (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e)

structure Installation (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) where
  S : Core t hd k
  h : Bounds t e (lateTable t) (Top.rules t.rates)
  roots : Roots t e hd k

def Installation.active (U : Installation t e hd k) : Active t e hd k :=
  Inputs.active (fun R => GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e) U.roots

structure Invocation (U : Installation t e hd k) where
  j : Internal d
  R : Frame j
  he : R.Exact
  entry : Large.Entry R
  compact : j.Compact
  unfinished : ¬ R.Reached hd
  f : R.ShortAnswers t.rules
  hf : ∀ z : R.Request t.rules, z.val.Good (f z)

namespace Invocation

variable {U : Installation t e hd k} (a : Invocation U)

abbrev hm := a.R.unfinished_mass hd a.unfinished
abbrev I := U.roots a.R a.he a.hm
abbrev X := Jobs.extraJobs a.R t e hd k
abbrev compare (y : Mixed.Ticket a.R e) (go : Mixed.Respond a.R t e a.X (.inl y)) :
    Supplier go U.S (lateTable t) y.frame :=
  supplier U.S U.h.paths (U.h.late a.j) y go
abbrev L := GI.Faithful.Ordinary.Frame.Enumeration.Core.dispatch U.S U.h U.active a.R a.he a.hm
abbrev P := Jobs.installed a.I U.S U.h (GI.Faithful.Ordinary.Frame.Enumeration.Core.top U.S) a.compare
abbrev root := Kernels.root a.R e a.X a.he a.hm
abbrev limit := Kernels.limit a.P a.f a.he a.hm
abbrev reached (z : a.X.Job) := Reach a.P a.f a.root (.inr z)
abbrev visited (y : Mixed.Ticket a.R e) := Reach a.P a.f a.root (.inl y)

def site (y : Mixed.Ticket a.R e) : Regular.Site where
  d := d
  hd := hd
  e := e
  k := k
  j := a.j
  R := a.R
  t := t
  table := lateTable t
  top := Top.rules t.rates
  S := U.S
  h := U.h
  T := (GI.Faithful.Ordinary.Frame.Enumeration.Core.top U.S)
  L := a.L
  W := Jobs.auxWire a.R t e hd k
  y := y
  f := a.f

theorem positive : 1 ≤ a.limit := by unfold limit Kernels.limit; omega

theorem measure : a.j.measure ≤ a.limit := by unfold limit Kernels.limit; omega

set_option exponentiation.threshold 1024 in
theorem count (x : (Jobs.family a.R t e hd k).Node) (hx : Reach a.P a.f a.root x) :
    a.P.count a.f x ≤ a.j.measure ^ (GI.Bound.HeightScale.visitExponent) :=
  hx.count.trans ((execution U.S U.h (GI.Faithful.Ordinary.Frame.Enumeration.Core.top U.S) a.L a.he a.hm).count a.f
    U.S.models U.S.estimates (program_balanced U.S U.h (GI.Faithful.Ordinary.Frame.Enumeration.Core.top U.S) a.L))

theorem correct (x : (Jobs.family a.R t e hd k).Node) :
    (Jobs.family a.R t e hd k).Good x ((a.P.execute x).run a.f) :=
  a.P.correct x a.f (program_correct U.S U.h (GI.Faithful.Ordinary.Frame.Enumeration.Core.top U.S) a.L) (fun z _ => a.hf z)

theorem cost {x : (Jobs.family a.R t e hd k).Node} (hx : Reach a.P a.f a.root x)
    (pay : ∀ x, Reach a.P a.f a.root x → Reach.Charged a.P a.f x) :
    (a.P.execute x).localCost a.f ≤ a.limit :=
  (hx.cost pay).trans (Nat.le_add_left _ _)

end Invocation

end GI.Quartic.OrdinaryRAM
