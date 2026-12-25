module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Probe.Model
public import GIReduce.Vector.Homogeneous.Quartic.Split.Probe.Coordinates

@[expose] public section

/-!
# The identity-operator query on the original points

All generator and coordinate lists are derived from the visible roots
and the given action. The image equivalence is used only to prove the
class bound and the dimension estimate.
-/

namespace GI.Vector.Homogeneous.Relative

noncomputable section

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Abelian.Types Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

def probeRoots := asMembers _ A.roots A.kernel

theorem probeRoots_generated : listGroup A.probeRoots = ⊤ :=
  asMembers_generated _ _ _

theorem probeRoots_length : A.probeRoots.length = A.roots.length := by
  rw [probeRoots,asMembers,List.length_map,List.length_attach]

theorem probe_class : GammaHat d A.probeImage :=
  GammaHat.of_injective A.probeIso.toMonoidHom A.probeIso.injective A.root_class

theorem probe_bounded : GammaHat d (Regular.lifted A.probeAction).left.range := by
  apply GI.Vector.Affine.bounded_image A.probeAction.left _ A.probe_class
  intro g hg
  apply ((Regular.lifted A.probeAction).left_eq_one g).mpr
  intro T
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact (A.probeAction.left_eq_one g).mp hg (T.val x)

def probeFrame : GI.Vector.Affine.Frame.{0,0} p P d where
  G := A.output.ker
  V := A.probeAction.operators
  finite := Regular.finite_operators _
  π := N.π.comap A.output.ker.subtype
  faithful := fun _ _ he => Subtype.ext (N.faithful he)
  points := N.points
  full := N.full
  gens := A.probeRoots
  generated := A.probeRoots_generated
  action := Regular.lifted A.probeAction
  coords := (A.probeAction.opCoordinates A.probeRoots N.coords A.probeRoots_generated).thin
  bounded := A.probe_bounded

theorem probe_width : A.probeFrame.width ≤ u^2 := by
  have := Regular.finite_operators A.probeAction
  exact ((A.probeAction.opCoordinates A.probeRoots N.coords
    A.probeRoots_generated).thin_width).trans A.probe_dimension

theorem probe_bounds (h : N.Bounds n) (hr : A.roots.length ≤ n^12) (hu : u ≤ n) :
    A.probeFrame.Bounds n :=
  ⟨h.large,h.characteristic,h.degree,
    A.probe_width.trans ((Nat.pow_le_pow_left hu _).trans
      (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le h.large) (by decide))),
    h.points,A.probeRoots_length.le.trans hr⟩

theorem probe_identity : (1 : A.probeAction.operators) ≠ 0 := by
  have := A.probe_nontrivial
  exact one_ne_zero

def probePair : A.probeFrame.VectorPair :=
  ⟨(1 : A.probeAction.operators),(1 : A.probeAction.operators),A.probe_identity,A.probe_identity⟩

end

end GI.Vector.Homogeneous.Relative
