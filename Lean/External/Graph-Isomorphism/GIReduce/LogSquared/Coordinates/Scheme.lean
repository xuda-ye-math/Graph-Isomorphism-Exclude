module

public import GIReduce.LogSquared.Coordinates.Combine
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Bounds

@[expose] public section

/-!
# Refining a scheme without changing its unselected projections
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section

variable {G : Type} [Group G] {ρ : LinearRight E G V} {D : Decomposition ρ}

namespace Refinement

variable [DecidableEq E] (R : Refinement D) (S : D.Scheme)
    (hd : 0 < finrank E V)

include hd

omit [DecidableEq E] in
theorem slot_nontrivial (D : Decomposition ρ) (x : D.X) : Nontrivial (D.V x) := by
  rw [D.dimensions] at hd
  exact finrank_pos_iff.mp (Nat.pos_of_ne_zero
    ((Finset.prod_ne_zero_iff.mp hd.ne') x (Finset.mem_univ _)))

def parts (x : D.X) : Pieces E (D.V x) :=
  let _ := slot_nontrivial hd D x
  Combine.attach (S.pieces x) (R.extra x) (R.tables x).isSome (Combine.inhabited _)
    (Combine.inhabited _)

abbrev Joint := Pieces.Label (R.parts S hd)

def prior (a : R.Joint S hd) : Pieces.Label S.pieces := fun x => (a x).1

def more (a : R.Joint S hd) : R.Labels := fun x => (a x).2

def act (a : R.Joint S hd) (g : G) : R.Joint S hd :=
  fun x => (S.labels.act (R.prior S hd a) g x, R.send (R.more S hd a) g x)

def labels : RightAction G (R.Joint S hd) where
  act := R.act S hd
  act_one a := funext fun x => Prod.ext (congrFun (S.labels.act_one (R.prior S hd a)) x)
    (R.send_one (R.more S hd a) x)
  act_mul a g h := funext fun x => Prod.ext
    (congrFun (S.labels.act_mul (R.prior S hd a) g h) x)
    (R.send_mul (R.more S hd a) g h x)

def scheme : D.Scheme where
  pieces := R.parts S hd
  labels := R.labels S hd
  carry a g x := Combine.carry (S.pieces _) (R.extra _) (S.pieces x) (R.extra x)
    (D.motion.lift g x) (stable (R.compatible g x))
    ⟨R.prior S hd a _⟩ ⟨R.more S hd a _⟩ ⟨R.prior S hd a x⟩ ⟨R.more S hd a x⟩
    (R.prior S hd a _) (R.more S hd a _) (S.labels.act (R.prior S hd a) g x)
    (R.send (R.more S hd a) g x) (S.carry _ g x)
    (fun v => (select_zero (R.compatible g x) _ v).mpr)

end Refinement
end

end GI.LogSquared.Coordinates

