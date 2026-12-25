module

public import GIReduce.Bound.LogSquared.Active.Numbered
public import GIReduce.Bound.LogSquared.Active.Late

@[expose] public section

/-!
# One bounded question on the marked permutation image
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

open GI.Abelian.Preliminary GI.Vector.Affine
variable (z : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)
variable (r : Mark q z) (ht : F.Exact)
variable (p : q.task.OrbitPair F z)

abbrev Cover := (shortMap q z r).range
abbrev Question := Request (Cover q z r)

def interpret : Cover q z r →* (q.task.orbitStructure F z hn).Ambient :=
  Affine.Marker.denote (q.task.gamma F) (base q z) r (q.task.orbitProjection F)
    (q.task.top F).range.subtype q.task.leaf.simple hn (q.task.top F).range.subtype_injective

theorem interpret_bijective : Function.Bijective (interpret q z hn r) :=
  Affine.Marker.bijective (q.task.gamma F) (base q z) r (q.task.orbitProjection F)
    (q.task.top F).range.subtype
    (q.task.top F).range.subtype_injective q.task.leaf.simple hn

def question : Option (Question q z r) :=
  Affine.Marker.next (q.task.gamma F) (base q z) r (q.task.orbitProjection F)
    (q.task.top F).range.subtype (q.task.top F).range.subtype_injective p.1 p.2

def answer (v : Tables.Answer (Cover q z r)) : q.Reply :=
  Affine.Marker.recover (q.task.gamma F) (base q z) r (q.task.orbitProjection F)
    (q.task.top F).range.subtype (q.task.top F).range.subtype_injective p.1 p.2 v

def Good (a : Question q z r) (v : a.Reply) :=
  Affine.Marker.good (q.task.gamma F) (base q z) r (q.task.orbitProjection F)
    (q.task.top F).range.subtype (q.task.top F).range.subtype_injective
    q.task.leaf.simple hn a v

def Fits (a : Question q z r) : Prop :=
  let n := degree q z r
  let b := z.orbitListBound (q.task.gamma F) F.degree
  a.first.length ≤ b + (q.task.leaf.frame.gens.length + (F.degree+n)*(n+F.degree)) ∧
    a.second.generators.length ≤ b

theorem fits (hp : q.task.OrbitShort F z p) (a : Question q z r)
    (ha : question q z r p = some a) : Fits q z r a := by
  apply Affine.Marker.step_sizes (q.task.gamma F) (base q z) r (q.task.orbitProjection F)
    (q.task.top F).range.subtype
    (q.task.top F).range.subtype_injective p.1 p.2 (fun _ => none) hp.1 hp.2 a
  rw [Affine.Marker.step_trace]
  exact Option.mem_toList.mpr ha

theorem correct (hp : q.task.OrbitExact F z p)
    (v : Tables.Answer (Cover q z r))
    (hv : ∀ a, question q z r p = some a → Good q z hn r a v) :
    q.Good (answer q z r p v) :=
  Affine.Marker.recover_good (q.task.gamma F) (base q z) r (q.task.orbitProjection F)
    (q.task.top F).range.subtype (q.task.top F).range.subtype_injective
    q.task.leaf.simple hn p.1 p.2 hp.1 hp.2 v hv


end GI.LogSquared.Wide.Active
end
