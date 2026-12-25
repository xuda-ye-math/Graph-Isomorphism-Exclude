module

public import GITheory.Group.Linear.Product

@[expose] public section

/-!
# Commuting families of linear representations

Only a specified finite set of indices is active in the proof. This
allows restriction to a submodule invariant under part of the family.
-/

namespace GI.Linear.Family

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : Finset ι) (f : ∀ i, G i →* (V ≃ₗ[K] V))

def Active : Prop := ∀ i ∈ s, f i ≠ 1

def Commuting : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ g : G i, ∀ h : G j, ∀ x : V,
    f i g (f j h x) = f j h (f i g x)

def Invariant (U : Submodule K V) : Prop :=
  ∀ i ∈ s, ∀ g : G i, ∀ x ∈ U, f i g x ∈ U

def Simple : Prop := ∀ U : Submodule K V, Invariant s f U → U = ⊥ ∨ U = ⊤

variable {s f}

theorem Active.nontrivial (ha : Active s f) {i : ι} (hi : i ∈ s) :
    Nontrivial V := by
  by_contra! hs
  exact ha i hi (MonoidHom.ext fun _ => LinearEquiv.ext fun _ => Subsingleton.elim _ _)

theorem Active.noncommuting [∀ i, Group.IsPerfect (G i)] (ha : Active s f)
    {i : ι} (hi : i ∈ s) : ¬ IsMulCommutative (f i).range := by
  have : Nontrivial (f i).range := (f i).range.nontrivial_iff_ne_bot.mpr
    (fun he => ha i hi (MonoidHom.range_eq_bot_iff.mp he))
  have := Group.IsPerfect.ofSurjective (f i).rangeRestrict_surjective
  intro h
  exact Group.IsPerfect.not_isSolvable (f i).range inferInstance

theorem Commuting.mono {t : Finset ι} (hc : Commuting s f) (ht : t ⊆ s) :
    Commuting t f :=
  fun i hi j hj => hc i (ht hi) j (ht hj)

theorem Invariant.mono {t : Finset ι} {U : Submodule K V} (hu : Invariant s f U)
    (ht : t ⊆ s) : Invariant t f U :=
  fun i hi => hu i (ht hi)

theorem Invariant.map_eq {U : Submodule K V} (hu : Invariant s f U)
    {i : ι} (hi : i ∈ s) (g : G i) : U.map (f i g).toLinearMap = U := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hu i hi g x hx
  intro x hx
  refine ⟨f i g⁻¹ x,hu i hi _ _ hx,?_⟩
  change f i g (f i g⁻¹ x) = x
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
  rfl

end GI.Linear.Family
