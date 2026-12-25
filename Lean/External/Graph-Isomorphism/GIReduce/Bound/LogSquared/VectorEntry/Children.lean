module

public import GIReduce.Bound.LogSquared.VectorEntry.Service

@[expose] public section

/-!
# Recursive addresses at unchanged homogeneous size
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track
universe i
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

structure Child (R : Frame j) (e : ℕ) where
  prime : ℕ
  [isPrime : Fact prime.Prime]
  points : Type
  [finite : Fintype points]
  [dec : DecidableEq points]
  dim : ℕ
  width : ℕ
  top : ℕ
  frame : GI.Vector.Affine.Frame.{0,0} prime points d
  problem : Relative frame dim width top
  bounded : frame.Bounds (size j e)
  sourced : GI.Vector.Source.Sourced frame.action (size j e)
  roots : problem.roots.length ≤ (size j e)^12
  reached : Track.Reaches R e problem.profile
  localMass : problem.profile.mass ≤ 2 * R.maxLog
  pair : frame.VectorPair

attribute [instance] Child.isPrime Child.finite Child.dec

def vectors (R : Frame j) (e : ℕ) : Tariff.Auxiliary.{1} where
  Job := Child R e
  Reply y := y.frame.Raw
  Good y := y.pair.Good
  label y := y.problem.profile.label
  mass y := y.problem.profile.mass
  positive y := by
    have h := y.problem.positive.trans_le
      (Mixed.Vector.bits_large (Fact.out : y.prime.Prime).one_lt y.dim)
    exact_mod_cast h

def vectorPort (inc : (vectors R e).Inclusion X) (z : (Track.family R e X).Node)
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (hn : N.Bounds (size j e)) (src : GI.Vector.Source.Sourced N.action (size j e))
    (hr : A.roots.length ≤ (size j e)^12)
    (path : Track.Reaches R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog) (y : N.VectorPair)
    (hs : Label.Step A.profile.label ((Track.family R e X).label z)) :
    (Track.family R e X).Port z N.Raw y.Good A.profile.mass :=
  let child : Child R e :=
    ⟨p,P,u,w,v,N,A,hn,src,hr,path,localMass,y⟩
  inc.restrict (Track.auxiliary z) child A.profile.mass le_rfl hs

end GI.LogSquared.Wide.VectorEntry
end
