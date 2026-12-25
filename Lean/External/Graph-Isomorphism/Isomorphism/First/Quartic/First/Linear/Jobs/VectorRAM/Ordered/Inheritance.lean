module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Homogeneous

@[expose] public section

/-!
# Inheritance of the point order and source through homogeneous calls

A live linear question carries the order of its leaf frame. A
nontrivial split changes the group and the vector module, but its
recursive frames retain the same source size and point order. Terminals
and trivial equations do not introduce recursive vector questions.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration.Prepared

open GI.Bound GI.Tasks GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {find : Monomial} {q : Rules} {hd : 5 ≤ d}

abbrev orderedChild (y : Child R t e) :=
  y.frame.points.Nodup ∧ GI.Vector.Source.Sourced y.frame.action (vectorSize t j)

def orderedJob (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) :
    (family R t e hd k).Job → Prop
  | .inl (.inl z) => z.data.equation.source.request.task.leaf.frame.points.Nodup
  | .inr (.inl y) => orderedChild y
  | _ => True

variable (S : Core t hd k) (price : Mixed.Budget t e) (grants : Reserve.Grants t find q j)
    (search : Search R t e find) (terminal : Terminal R t e)

variable {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (hn : N.Bounds (vectorSize t j)) (hr : A.roots.length ≤ (vectorSize t j)^12)
    (path : Mixed.Reached R e A.profile) (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Mixed.family R e (family R t e hd k)).Node)
    (go : Mixed.Respond R t e (family R t e hd k) z)
    (hl : (Mixed.family R e (family R t e hd k)).label z = A.profile.label)
    (hm : (Mixed.family R e (family R t e hd k)).mass z = A.profile.mass)

theorem homogeneous_order (y : N.VectorPair)
    (finish : N.Raw → (Mixed.family R e (family R t e hd k)).Reply z)
    (sound : ∀ a, y.Good a → (Mixed.family R e (family R t e hd k)).Good z (finish a))
    (f : R.ShortAnswers t.rules) (honest : Honest go f) (nodup : N.points.Nodup)
    (src : GI.Vector.Source.Sourced N.action (vectorSize t j)) :
    Mixed.Meets (family R t e hd k) z (orderedJob R t e hd k)
      ((homogeneous S price grants search terminal N A hn hr path localMass z go hl hm
        y finish sound).visits f) := by
  dsimp only [homogeneous,service,charged]
  split
  · exact Mixed.meets_nil
  · rename_i b _
    exact splitCase_meets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b.branch f
      honest.1 honest.2 _ (fun _ same lift => ⟨same nodup,lift src⟩) (fun _ _ => True.intro)

theorem transport_order (x y : N.V)
    (finish : N.Raw → (Mixed.family R e (family R t e hd k)).Reply z)
    (sound : ∀ a, answers a = A.denote ⁻¹' {g | A.linear.act g x = y} →
      Tables.Compact (Fintype.card P) a → (Mixed.family R e (family R t e hd k)).Good z (finish a))
    (f : R.ShortAnswers t.rules) (honest : Honest go f) (nodup : N.points.Nodup)
    (src : GI.Vector.Source.Sourced N.action (vectorSize t j)) :
    Mixed.Meets (family R t e hd k) z (orderedJob R t e hd k) ((Transport.solve z go
      (homogeneous S price grants search terminal) N A hn hr path localMass hl hm x y
      finish sound).visits f) := by
  by_cases hz : x = 0 ∨ y = 0
  · simp only [Transport.solve,dite_eq_left hz]
    exact Mixed.meets_nil
  · simp only [Transport.solve,dite_eq_right hz]
    apply homogeneous_order
    · exact honest
    · exact nodup
    exact src

end GI.Faithful.Ordinary.Frame.Enumeration.Prepared
