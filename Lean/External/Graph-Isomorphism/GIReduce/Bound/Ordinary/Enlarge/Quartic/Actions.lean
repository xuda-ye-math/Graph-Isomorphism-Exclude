module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Active
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Stages

@[expose] public section

/-!
# Closing the mixed family under homogeneous recursion

A comparison, the regular probe and any further nonzero block pair
run the very same transport service. Each subproblem retains its
path. A split may also ask one preliminary question on its cells.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Elementary

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {hd : 5 ≤ d} {X : Tariff.Auxiliary.{1}}

def vectorInclusion (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ)
    (X : Tariff.Auxiliary.{1}) : (vectors R t e).Inclusion (extended R t e hd k X) :=
  ((vectors R t e).inl X).trans (Tariff.Auxiliary.inr _ _)

def extraInclusion (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ)
    (X : Tariff.Auxiliary.{1}) : X.Inclusion (extended R t e hd k X) :=
  ((vectors R t e).inr X).trans (Tariff.Auxiliary.inr _ _)

abbrev AttachmentActions (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ)
    (X : Tariff.Auxiliary.{1}) :=
  ∀ z : X.Job, ∀ go : Mixed.Respond R t e (extended R t e hd k X) (.inr (.inr (.inr z))),
    Branch.Action go (work t j) (calls t j)

structure Inputs (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ)
    (X : Tariff.Auxiliary.{1}) where
  vector : VectorService R t e (extended R t e hd k X)
  principal : ∀ L : Linear R t hd k, L.stages X e
  orbit : ∀ z : Orbit.Job R t e hd k, Orbit.stages X z
  attachment : AttachmentActions R t e hd k X

namespace Inputs

variable (I : Inputs R t e hd k X)

def run : ∀ z (go : Mixed.Respond R t e (extended R t e hd k X) (.inr z)),
    Branch.Action go (work t j) (calls t j)
  | .inl (.inl z), go => Linear.route X I.vector I.principal z go
  | .inl (.inr z), go => Orbit.route X z (I.orbit z) go
  | .inr (.inl z), go =>
    @I.vector z.prime z.dim z.width z.top z.isPrime z.points z.finite z.dec
      z.frame z.problem z.bounded z.roots z.reached z.localMass _ go rfl rfl
      z.pair (fun a => a) (fun _ h => h)
  | .inr (.inr z), go => I.attachment z go

def addresses : Addresses R t e hd k where
  X := extended R t e hd k X
  linear := (Tariff.Auxiliary.inl _ _).trans (Tariff.Auxiliary.inl _ _)
  orbit := (Tariff.Auxiliary.inr _ _).trans (Tariff.Auxiliary.inl _ _)
  run := I.run

def active (X : ∀ {j : Internal d}, Frame j → Tariff.Auxiliary.{1})
    (H : ∀ {j : Internal d} (R : Frame j), R.Exact → 0 < R.taskMass →
      Inputs R t e hd k (X R)) : Active t e hd k where
  atRoot R he hm := (H R he hm).addresses

end Inputs

end GI.Faithful.Ordinary.Frame.Quartic
