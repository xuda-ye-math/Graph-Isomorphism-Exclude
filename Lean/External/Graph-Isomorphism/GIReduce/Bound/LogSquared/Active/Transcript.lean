module

public import GIReduce.Bound.LogSquared.Active.Presentation

@[expose] public section

/-!
# A full request and a controlled central discrepancy on the marked chart
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Active
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
variable (ha : ¬ q.task.topOnly F)
    (hi : q.Inside (F.partSlice (some false)) F.leftover) (main : GI.CFSG)

open GI.Abelian.Preliminary GI.Vector.Affine GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable (z : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)
    (r : Mark q z)

def center := (presentation q z r).denotedCenter (interpret q z hn r)

include ha in
theorem center_bound (models : GI.CFSG.Factors) :
    GI.Abelian.Preliminary.Cover.Chart.CenterBound (center q z hn r)
      (q.task.orbitStructure F z hn).top (q.task.orbitMass F z) :=
  (presentation_valid q z hn r).center_control (K := q.task.OrbitFamily F z)
    (q.task.orbit_moves F z hn) (q.task.orbit_uniform F z hn) models
    (v := q.task.orbitWeight F z) (q.task.orbit_admissible F z hn ha)

variable (a : Question q z r)

def guard := a.Normalized (interpret q z hn r) (q.task.orbitStructure F z hn).top
    (q.task.orbitStructure F z hn).product

theorem full : a.Full (interpret q z hn r) :=
  Set.preimage_image_eq _ (interpret_bijective q z hn r).1

def script := (presentation q z r).run (presentation q z r).computed a (chartLifts q z r a)

theorem script_spec (h : guard q z hn r a) :
    Spec a (interpret q z hn r) (center q z hn r) (script q z r a) :=
  (presentation_valid q z hn r).run_spec (K := q.task.OrbitFamily F z)
    (q.task.orbit_moves F z hn) (q.task.orbit_uniform F z hn) a (chartLifts q z r a)
    (full q z hn r a) h


end GI.LogSquared.Wide.Active
end
