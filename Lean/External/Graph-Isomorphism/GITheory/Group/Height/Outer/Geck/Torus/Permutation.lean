module

public import GITheory.Group.Height.Outer.Geck.Torus.Kernel

@[expose] public section

/-!
# Permutation of the root subgroups

The permutation domain is the range of the subgroup family. This
makes the construction independent of the choice of labels and keeps
the degree bounded by the number of roots.
-/

namespace GI.Geck.Bruhat

open scoped Pointwise

variable {G I : Type*} [Group G] {A : Subgroup (MulAut G)} {X : I → Subgroup G}

/-- An automorphism subgroup acts on a family of root subgroups. -/
def PermutesRoots (A : Subgroup (MulAut G)) (X : I → Subgroup G) : Prop :=
  ∀ (a : A) i, ∃ j, (X i).map a.val.toMonoidHom = X j

namespace PermutesRoots

variable (p : PermutesRoots A X)

include p in
theorem maps (a : A) (Y : Set.range X) : a.val • Y.val ∈ Set.range X := by
  obtain ⟨i,hi⟩ := Y.property
  obtain ⟨j,hj⟩ := p a i
  exact ⟨j,by rw [← hi]; exact hj.symm⟩

def permutation : A →* Equiv.Perm (Set.range X) :=
  MonoidHom.mk' (fun a =>
    { toFun := fun Y => ⟨a.val • Y.val,p.maps a Y⟩
      invFun := fun Y => ⟨(a⁻¹).val • Y.val,p.maps a⁻¹ Y⟩
      left_inv := fun Y => Subtype.ext (inv_smul_smul a.val Y.val)
      right_inv := fun Y => Subtype.ext (smul_inv_smul a.val Y.val) })
    (fun a b => Equiv.ext fun Y => Subtype.ext (mul_smul a.val b.val Y.val))

theorem permutation_apply (a : A) (Y : Set.range X) :
    (p.permutation a Y).val = Y.val.map a.val.toMonoidHom := rfl

theorem mem_kernel (a : A) : a ∈ p.permutation.ker ↔
    ∀ i, (X i).map a.val.toMonoidHom = X i := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro ha i
    let Y : Set.range X := ⟨X i,i,rfl⟩
    exact congrArg (fun σ : Equiv.Perm (Set.range X) => (σ Y).val) ha
  intro ha
  apply Equiv.ext
  rintro ⟨_,i,rfl⟩
  exact Subtype.ext (ha i)

end PermutesRoots

namespace RootWeights

variable {H : Subgroup G} {F : I → Type*} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    (w : RootWeights H X F)

theorem kernel_metabelian (p : PermutesRoots A X)
    (ht : ∀ a : A, H.map a.val.toMonoidHom = H) (hs : w.Squares)
    (gen : (⨆ i, X i) = ⊤) : Subgroup.derivedSeries p.permutation.ker 2 = ⊥ :=
  w.metabelian (A.subtype.comp p.permutation.ker.subtype)
    (fun a => (p.mem_kernel a.val).mp a.property) (fun a => ht a.val) hs
    (A.subtype_injective.comp p.permutation.ker.subtype_injective) gen

end RootWeights

end GI.Geck.Bruhat
