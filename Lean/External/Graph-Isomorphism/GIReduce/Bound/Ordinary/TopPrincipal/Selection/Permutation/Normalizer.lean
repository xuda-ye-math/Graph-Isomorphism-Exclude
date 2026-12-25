module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Permutation.Stabilizer

@[expose] public section

/-!
# Intrinsic slot stabilizers and inner automorphisms

Distinct selected lifts have commuting images. If the same lift occurred
twice, its simple quotient would be commutative. Consequently the
permutation is uniquely determined by conjugation and each stabilizer
is the full normalizer of its lift.
-/

namespace GI.Vector.Affine.Frame.Selection

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}
    {B : N.Packing K a R} (z : Selection B)

theorem U_injective : Function.Injective z.family.U := by
  intro i j he
  by_contra hn
  apply Group.IsPerfect.not_isMulCommutative (z.family.T i)
  apply isMulCommutative_iff.mpr
  intro x y
  obtain ⟨u,rfl⟩ := (z.family.slot i).onto x
  obtain ⟨v,rfl⟩ := (z.family.slot i).onto y
  rw [← map_mul,← map_mul]
  apply (z.family.slot i).agree
  rw [Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul]
  exact z.family.left_commutes z.commute i j hn _ u.property _ (he.le v.property)

theorem π_unique (f : N.G →* Equiv.Perm z.family.I)
    (hf : ∀ g i, z.family.U (f g i) = (z.family.U i).map (MulAut.conj g).toMonoidHom) :
    f = z.π := by
  apply MonoidHom.ext
  intro g
  apply Equiv.ext
  intro i
  exact z.U_injective ((hf g i).trans (z.U_π g i).symm)

variable (i : z.family.I)

theorem slotStabilizer_eq :
    z.slotStabilizer i = Subgroup.normalizer (z.family.U i : Set N.G) := by
  ext g
  erw [mem_slotStabilizer,Subgroup.mem_normalizer_iff_map_conj_eq,← z.U_π g i]
  exact z.U_injective.eq_iff.symm

theorem le_slotStabilizer : z.family.U i ≤ z.slotStabilizer i := by
  rw [slotStabilizer_eq]
  exact Subgroup.le_normalizer

theorem localAut_inner (u : z.family.U i) :
    z.localAut i (Subgroup.inclusion (z.le_slotStabilizer i) u) =
      MulAut.conj ((z.family.slot i).π u) := by
  apply MulEquiv.ext
  intro t
  obtain ⟨v,rfl⟩ := (z.family.slot i).onto t
  rw [localAut_apply,MulAut.conj_apply,← map_inv,← map_mul,← map_mul]
  rfl

theorem inner_le_localAut : Simple.inner (z.family.T i) ≤ (z.localAut i).range := by
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,rfl⟩ := (z.family.slot i).onto t
  exact ⟨_,z.localAut_inner i u⟩

end GI.Vector.Affine.Frame.Selection
