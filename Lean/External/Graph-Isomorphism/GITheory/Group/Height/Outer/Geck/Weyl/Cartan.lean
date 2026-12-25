module

public import GITheory.Group.Height.Outer.Geck.Weyl.Color
public import GITheory.Group.Height.Outer.Geck.Weyl.Projection

@[expose] public section

/-!
# The Weyl action on the Geck Cartan block

Use the integral simple-coroot basis before casting to the field.
Testing the Cartan block on all Weyl translates of these coordinate
functionals allows composition and inversion in every characteristic.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} {K : Type*} [Field K]

def corootCoeff (w : P.weylGroup) (j k : b.support) : ℤ :=
  coord b.flip (P.coroot (P.weylGroupToPerm w j)) k

theorem corootCoeff_one (j k : b.support) :
    corootCoeff (1 : P.weylGroup) j k = if j = k then 1 else 0 := by
  change coord b.flip (P.flip.root j) k = _
  rw [coord_simple (b := b.flip) j]
  change (Finsupp.single j (1:ℤ) : b.support →₀ ℤ) k = _
  rw [Finsupp.single_apply]

theorem corootCoeff_reflect (w : P.weylGroup) (i j k : b.support) :
    corootCoeff (w * weylGroup.ofIdx P i) j k =
      corootCoeff w j k - b.cartanMatrix i j * corootCoeff w i k := by
  have he : P.pairing (P.weylGroupToPerm w i) (P.weylGroupToPerm w j) = P.pairing i j :=
    w.val.toHom.pairing
  have hi := root_span P.flip (P.weylGroupToPerm w i)
  have hj := root_span P.flip (P.weylGroupToPerm w j)
  unfold corootCoeff
  erw [mul_ofIdx,map_mul,Equiv.Perm.mul_apply,ofIdx_perm,P.coroot_reflectionPerm,
    P.coreflection_apply_coroot,he,cartan_pairing,sub_eq_add_neg,← neg_smul,
    coord_add b.flip hj (Submodule.smul_mem _ _ hi),coord_zsmul b.flip hi,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,neg_mul,sub_eq_add_neg]
  rfl

namespace Coloring

variable (s : Coloring b)

def entry (w : P.weylGroup) (x : Index b → K) (k : b.support) : K :=
  ∑ j : b.support, (s.sign j : K) * (corootCoeff w j k : K) * x (.inl j)

theorem entry_one (x : Index b → K) (k : b.support) :
    s.entry 1 x k = (s.sign k : K) * x (.inl k) := by
  unfold entry
  rw [Finset.sum_eq_single k]
  · simp [corootCoeff_one]
  · intro j _ hj
    simp [corootCoeff_one,hj]
  · simp

def Acts (w : P.weylGroup) (g : Rep b K) : Prop :=
  ∀ v x k, s.entry v (g x) k = s.entry (v*w) x k

theorem acts_one : s.Acts (1 : P.weylGroup) (1 : Rep b K) := by
  intro v x k
  rw [mul_one]
  rfl

variable {s} {w v : P.weylGroup} {g h : Rep b K}

theorem Acts.mul (hg : s.Acts w g) (hh : s.Acts v h) : s.Acts (w*v) (g*h) := by
  intro u x k
  rw [mul_apply_eq_comp,hg,hh,mul_assoc]

theorem Acts.inv (hg : s.Acts w g) : s.Acts w⁻¹ g⁻¹ := by
  intro u x k
  have he := hg (u*w⁻¹) (g⁻¹ x) k
  rw [inv_mul_cancel_right,← mul_apply_eq_comp,mul_inv_cancel] at he
  exact he.symm

variable [Fintype ι] [P.IsReduced] (s)

theorem acts_torus (i : b.support) (c : Kˣ) : s.Acts 1 (torus i c) := by
  intro u x k
  simp only [entry,torus_left,mul_one]

theorem acts_weyl (i : b.support) (c : Kˣ) : s.Acts (weylGroup.ofIdx P i) (weyl i c) := by
  intro v x k
  simp only [entry,weyl_cartan,corootCoeff_reflect,Int.cast_sub,Int.cast_mul,
    mul_sub,sub_mul,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl,total,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have he := congrArg (Int.cast : ℤ → K) (s.cartan i j)
    simp only [Int.cast_mul] at he
    linear_combination (corootCoeff v i k : K) * x (.inl j) * he
  · intro j _ hj
    simp [hj]
  · simp

end Coloring
end GI.Geck.Bruhat
end
