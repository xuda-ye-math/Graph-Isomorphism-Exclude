module

public import GIReduce.Vector.Affine.Principal.Regular
public import GITheory.Vector.Affine.Principal.DefectBound

@[expose] public section

/-!
# The small quotient for an abelian layer

The projective image has size at most the square of the input dimension.
The conjugation image is bounded by the product of this size and its
automorphism count. Its regular action gives an explicit quotient.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

open scoped commutatorElement IsMulCommutative

def abelianCap (m : ℕ) := (m^2)^(Nat.log 2 (m^2)+1)

namespace AbelianLayer

variable {K : N.NormalNode} (u : N.AbelianLayer K)

theorem commutator_scalar (x y : u.upper.group) :
    N.action.act (⁅x,y⁆ : u.upper.group).val⁻¹ ∈ N.action.intertwiners ⊤ := by
  let q := (QuotientGroup.mk' u.lower.group).subgroupMap u.upper.group
  have hq : q.ker = u.lower.group.subgroupOf u.upper.group := by
    rw [show q = _ from rfl,Subgroup.ker_subgroupMap,QuotientGroup.ker_mk']
  have hc : ⁅x,y⁆ ∈ q.ker := by
    have : IsMulCommutative (Subgroup.map (QuotientGroup.mk' u.lower.group) u.upper.group) :=
      u.comm
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm (q x) (q y)
  exact (N.scalar_iff _).mp (u.scalar (u.lower.group.inv_mem (hq.le hc)))

variable (he : IsField (N.action.intertwiners ⊤)) [Nontrivial N.V]

include he in
theorem size :
    Nat.card (N.action.projected u.upper.group).range ≤
      N.action.slotDegree u.upper.group :=
  N.action.abelian_projected_size _ he u.center u.commutator_scalar

include he in
theorem action_size :
    Nat.card (N.action.layerAction u.upper.group).range ≤ abelianCap N.dimension := by
  have h := (u.size he).trans (N.action.slotDegree_le _)
  rw [← N.dimension_eq] at h
  have hp : 0 < N.dimension := N.dimension_pos_iff.mpr inferInstance
  refine (N.action.layerAction_bound _ he).trans ((Nat.pow_le_pow_left h _).trans ?_)
  exact Nat.pow_le_pow_right (Nat.pow_pos hp) (Nat.succ_le_succ (Nat.log_mono_right h))

omit [Nontrivial N.V] in
theorem active_slot : ∃ g ∈ u.upper.group, N.action.act g ∉ N.action.intertwiners ⊤ := by
  by_contra! h
  exact u.active fun g hg => (N.scalar_iff _).mpr (h g hg)

include he in
omit [Nontrivial N.V] in
theorem degree_two : 2 ≤ N.action.slotDegree u.upper.group :=
  N.action.slotDegree_two he _ u.active_slot

include he in
theorem simple (hs : N.action.Simple) : IsSimpleRing (N.action.layerAlgebra u.upper.group) := by
  have := N.action.normal_semisimple he hs u.upper.group
  exact N.action.layer_simple he _ u.center

def algebraData : Coordinates (ZMod p) (N.action.layerAlgebra u.upper.group) :=
  Matrix.data N.coords.endomorphisms (N.layerRows u.upper.gens) _
    (by rw [N.layerRows_span,u.upper.generated])

def quotient (he : IsField (N.action.intertwiners ⊤)) :
    N.LayerMap u.upper.group := by
  let q := N.action.layerAction u.upper.group
  let _ := decideAutomorphism u.algebraData
  exact {
    size := (SmallImage.images q N.gens (abelianCap N.dimension)).length
    map := SmallImage.presentation q N.gens _ N.generated (u.action_size he)
    exact := SmallImage.presentation_ker q N.gens N.generated _ (u.action_size he) }

theorem quotient_degree :
    (u.quotient he).size = Nat.card (N.action.layerAction u.upper.group).range := by
  let _ := decideAutomorphism u.algebraData
  exact SmallImage.length _ N.gens N.generated _ (u.action_size he)

end AbelianLayer
end GI.Vector.Affine.Frame
