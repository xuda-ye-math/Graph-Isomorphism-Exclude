module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Kernel

@[expose] public section

/-!
# Direct transport when the linear image is solvable

The cover need not be solvable. The affine selector only sees the
image of the given linear action. A cyclic top kernel and a solvable
top give one sufficient condition for this direct branch.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Faithful GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables

variable {p d u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

theorem solvable_image (A : Relative N u w t) (h : Group.IsSolvable A.G) :
    Group.IsSolvable N.action.left.range := by
  apply solvable_range_via A.denote (MonoidHom.id _) _ (by infer_instance)
  intro g hg
  exact (A.joint_kernel.le.trans inf_le_right : A.denote.ker ≤ N.action.left.ker) hg

theorem solvable_extension (A : Relative N u w t) (C : Split.Cyclic A.top.ker d u)
    (hc : C.D = ⊤) (ht : Group.IsSolvable A.Q) :
    Group.IsSolvable N.action.left.range := by
  have h : IsCyclic A.top.ker := by
    have hd := C.cyclic
    rw [hc] at hd
    exact isCyclic_of_surjective _ (Subgroup.topEquiv (G := ↥A.top.ker)).surjective
  have : Group.IsSolvable A.top.ker :=
    Group.isSolvable_of_comm (isMulCommutative_iff.mp IsCyclic.isMulCommutative)
  apply A.solvable_image
  exact Group.isSolvable_of_ker_le_range A.top.ker.subtype A.top (by rw [Subgroup.subtype_range])

namespace Direct

variable (h : Group.IsSolvable N.action.left.range) (y : N.VectorPair)

def equation : Dispatch.Affine (N.asSolvable h) where
  f g := N.action.act g y.source - y.source
  cocycle g r := by
    change N.action.act (g*r) y.source - y.source =
      N.action.act r (N.action.act g y.source - y.source) +
        (N.action.act r y.source - y.source)
    erw [LinearRight.act_mul,map_sub,sub_add_sub_cancel]
  target := y.target - y.source

theorem exact_equation : (equation h y).solutions = y.solutions := by
  ext g
  change N.action.act g y.source - y.source = y.target - y.source ↔ _
  rw [sub_left_inj]
  rfl

variable [DecidableEq P]

def run := (equation h y).solve (Dispatch.effective p P)

def reply : N.Raw := shrink (presentation N) (run h y).answer

theorem correct : y.Good (reply h y) := by
  refine ⟨(shrink_exact _ _).trans ((run h y).correct.trans (exact_equation h y)),?_⟩
  intro z hz
  rw [Nat.card_eq_fintype_card,← sq]
  exact shrink_compact (presentation N) (run h y).answer z hz

theorem work : (run h y).work ≤ (N.dimension + 1)^30 :=
  (equation h y).solve_work _

end Direct
end GI.Vector.Homogeneous.Relative
