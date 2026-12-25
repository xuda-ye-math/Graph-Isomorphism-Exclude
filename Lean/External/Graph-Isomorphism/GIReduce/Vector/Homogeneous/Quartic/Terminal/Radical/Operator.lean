module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Cost

@[expose] public section

/-!
# Recovering the kernel of a solvable linear image

The regular representation of the operator algebra separates all
matrices at its identity. This remains true on the zero module.
Solving the resulting affine equation returns the stabilizer on
the supplied permutation cover.
-/

namespace GI.Vector.Homogeneous.Terminal.Radical.Operator

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Abelian.Types GI.Tables

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (h : Group.IsSolvable N.action.left.range)

def test (g : N.G) : Bool :=
  let _ := N.coords.endomorphisms.decEq
  decide (N.action.act g = 1)

theorem test_iff (g : N.G) : test N g ↔ N.action.left.rangeRestrict g = 1 := by
  let _ := N.coords.endomorphisms.decEq
  rw [test,decide_eq_true_eq,Subtype.ext_iff]
  change N.action.act g = 1 ↔ N.action.left g = 1
  rw [N.action.left_eq_one]
  exact LinearMap.ext_iff

def frame : Dispatch.Frame p P where
  G := N.G
  V := N.action.operators
  finite := Regular.finite_operators _
  π := N.π
  faithful := N.faithful
  points := N.points
  full := N.full
  gens := N.gens
  generated := N.generated
  action := Regular.lifted N.action
  coords := N.action.opCoordinates N.gens N.coords N.generated
  solvable := by
    apply solvable_range_via N.action.left (MonoidHom.id _) _ h
    intro g hg
    apply ((Regular.lifted N.action).left_eq_one g).mpr
    intro T
    exact Subtype.ext (LinearMap.ext fun x =>
      ((N.action.left_eq_one g).mp hg) (T.val x))

def equation : Dispatch.Affine (frame N h) where
  f g := (Regular.lifted N.action).act g 1 - (1 : N.action.operators)
  cocycle g r := by
    change (Regular.lifted N.action).act (g*r) 1 - 1 =
      (Regular.lifted N.action).act r ((Regular.lifted N.action).act g 1 - 1) +
        ((Regular.lifted N.action).act r 1 - 1)
    erw [LinearRight.act_mul,map_sub,sub_add_sub_cancel]
  target := 0

theorem equation_exact : (equation N h).solutions = (N.action.left.ker : Set N.G) := by
  ext g
  change (Regular.lifted N.action).act g 1 - 1 = 0 ↔ _
  erw [sub_eq_zero]
  exact Set.ext_iff.mp (Regular.lifted_exact N.action) g

variable [DecidableEq P]

def solve := (equation N h).solve (Dispatch.effective p P)

def kernel : List N.G := ((solve N h).answer.map GeneratorCoset.generators).getD []

theorem kernel_eq : listGroup (kernel N h) = N.action.left.ker := by
  have he : answers (solve N h).answer = RightSet N.action.left.ker (1 : N.G) := by
    refine (solve N h).correct.trans ((equation_exact N h).trans ?_)
    ext g
    rw [mem_rightSet,inv_one,mul_one]
    rfl
  cases e : (solve N h).answer with
  | none =>
    rw [e] at he
    exact False.elim (show (1 : N.G) ∈ answers (none : Option (GeneratorCoset N.G)) from
      he.ge (mem_rightSet_self _ _))
  | some z =>
    rw [e] at he
    rw [kernel,e]
    exact ((rightSet_eq_iff _ _ z.rep (1 : N.G)).mp he).1

set_option exponentiation.threshold 26715 in
theorem units (hn : N.Bounds n) (hd : d ≤ n) :
    Dispatch.Cost.Transition.affine (equation N h) ≤ n^26715 := by
  have h₂ := (by decide : 2 ≤ 16).trans hn.large
  apply Relative.expand _ hn hd _ hn.points hn.gens
  have ht := N.action.opCoordinates_length N.gens N.coords N.generated
  have hm := Size.mul ((le_max_left _ _).trans hn.width) ((le_max_right _ _).trans hn.width)
  exact max_le (ht.1.trans (Size.plus h₂ hm (Size.one (by omega))))
    (ht.2.le.trans (Size.up h₂ hm (by decide)))

end GI.Vector.Homogeneous.Terminal.Radical.Operator
