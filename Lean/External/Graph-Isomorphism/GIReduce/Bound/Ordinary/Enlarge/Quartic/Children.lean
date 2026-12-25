module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Vector

@[expose] public section

/-!
# Recursive addresses for homogeneous subproblems

Each child carries a nonzero pair and the actual path to its
relative group. The point domain and the list of kernel generators
are checked against the same root envelope as the parent.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tasks GI.Vector.Homogeneous

universe i

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]

structure Child (R : Frame j) (t : Raised.Plan) (e : ℕ) where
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
  bounded : frame.Bounds (vectorSize t j)
  roots : problem.roots.length ≤ (vectorSize t j)^12
  reached : Mixed.Reached R e problem.profile
  localMass : problem.profile.mass ≤ 2 * R.maxLog
  pair : frame.VectorPair

attribute [instance] Child.isPrime Child.finite Child.dec

def vectors (R : Frame j) (t : Raised.Plan) (e : ℕ) : Tariff.Auxiliary.{1} where
  Job := Child R t e
  Reply y := y.frame.Raw
  Good y := y.pair.Good
  label y := y.problem.profile.label
  mass y := y.problem.profile.mass
  positive y := by
    have h := y.problem.positive.trans_le
      (Mixed.Vector.bits_large (Fact.out : y.prime.Prime).one_lt y.dim)
    exact_mod_cast h

def vectorPort (inc : (vectors R t e).Inclusion X) (z : (Mixed.family R e X).Node)
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (hn : N.Bounds (vectorSize t j)) (hr : A.roots.length ≤ (vectorSize t j)^12)
    (path : Mixed.Reached R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog) (y : N.VectorPair)
    (hs : Label.Step A.profile.label ((Mixed.family R e X).label z)) :
    (Mixed.family R e X).Port z N.Raw y.Good A.profile.mass :=
  let child : Child R t e :=
    ⟨p,P,u,w,v,N,A,hn,hr,path,localMass,y⟩
  Mixed.included z inc child A.profile.mass le_rfl hs

end GI.Faithful.Ordinary.Frame.Quartic
