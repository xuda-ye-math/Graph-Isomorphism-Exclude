module

public import GIReduce.Bound.Enumeration.Ordinary.Source.Entries
public import GIReduce.Bound.Enumeration.Ordinary.Installed
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Dialogue
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Live

@[expose] public section

/-!
# One homogeneous entry point for all nonzero vector jobs

An address records hypotheses about its semantic location in the
mixed recursion. The machine sees only the common vector word.
The last two equalities identify exactly what is read and written
when a homogeneous call occupies an address of a different origin.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

abbrev VectorJob (R : Frame j) (t : Raised.Plan) (e : ℕ) :=
  GI.Faithful.Ordinary.Frame.Enumeration.Child R t e

structure Port (z : (extraJobs R t e hd k).Job) where
  job : VectorJob R t e
  label : (family R t e hd k).label (.inr z) = job.problem.profile.label
  mass : (family R t e hd k).mass (.inr z) = job.problem.profile.mass
  finish : job.frame.Raw → (extraJobs R t e hd k).Reply z
  sound : ∀ r, job.pair.Good r → (extraJobs R t e hd k).Good z (finish r)
  input : (packetAt z).word = (Visible.recursive job).word
  output : ∀ r, (packetAt z).output (finish r) = vectorReply job.frame r

namespace Port

variable {z : (extraJobs R t e hd k).Job} (c : Port z)

abbrev action (P : Plan R t e hd k) (V : VectorService R t e (extraJobs R t e hd k)) :
    Step P z :=
  @V c.job.prime c.job.dim c.job.width c.job.top c.job.isPrime
    c.job.points c.job.finite c.job.dec c.job.frame c.job.problem c.job.bounded c.job.roots
    c.job.reached c.job.localMass (.inr z) (P.recall (.inr z)) c.label c.mass
    c.job.pair c.finish c.sound

def recursive (y : VectorJob R t e) :
    Port (hd := hd) (k := k) (.inr (.inl y)) where
  job := y
  label := rfl
  mass := rfl
  finish := id
  sound := fun _ h => h
  input := Visible.recursive_word _
  output _ := rfl

end Port

def Serves (a : Invocation U) (ok : Regular.Layers.Source → Prop) : Prop :=
  ∀ z : a.X.Job, a.reached z → ∀ c : Port z,
    GI.Vector.Source.Sourced c.job.frame.action (vectorSize t a.j) → Visible.Displays a.P a.f z
    (c.action a.P a.I.vector) ok

end GI.Quartic.Large.Linear.Jobs.VectorRAM
