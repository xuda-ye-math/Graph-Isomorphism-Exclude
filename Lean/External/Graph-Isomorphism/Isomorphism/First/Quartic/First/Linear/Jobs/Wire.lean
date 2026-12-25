module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Active
public import Isomorphism.First.Quartic.Ordinary.Residual.Mixed
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Actions

@[expose] public section

/-!
# Encoding every auxiliary address in the mixed family

The descendants reached from either active equation use the same
vector and chart formats used by the corresponding recursive jobs.
Every return word determines the complete reply at a fixed address.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Frame.Quartic (fullAttachments)

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

open GI.Quartic.OrdinaryRAM

abbrev extraJobs (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) :=
  extended R t e hd k (fullAttachments R t e)

def packetAt :
    ∀ z : (extraJobs R t e hd k).Job, Packet ((extraJobs R t e hd k).Reply z)
  | .inl (.inl z) => linear z
  | .inl (.inr z) => orbit z
  | .inr (.inl z) => childPacket z
  | .inr (.inr z) => attachmentPacket z

def extra (z : (extraJobs R t e hd k).Job) := (packetAt z).input

def returned (z : (extraJobs R t e hd k).Job) := (packetAt z).output

theorem returned_injective (z : (extraJobs R t e hd k).Job) :
    Function.Injective (returned z) := (packetAt z).faithful

def auxWire (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) :
    AuxWire (extraJobs R t e hd k) where
  input := extra
  output := returned

abbrev mixedWire (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) :=
  (auxWire R t e hd k).wire R e t.rules

end GI.Quartic.Large.Linear.Jobs
