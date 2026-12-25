module

public import GITheory.Group.Linear.Family.Restriction

@[expose] public section

/-!
# Visibility of each factor on smaller invariant subspaces

The common fixed space of one factor is invariant under the full
commuting family. In an irreducible representation it is zero for
each active factor.
-/

namespace GI.Linear.Family

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {s : Finset ι} (f : ∀ i, G i →* (V ≃ₗ[K] V))

def fixed (i : ι) : Submodule K V where
  carrier := {x | ∀ g, f i g x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' := by
    intro x y hx hy g
    rw [map_add,hx g,hy g]
  smul_mem' := by
    intro c x hx g
    rw [map_smul,hx g]

variable {f}

theorem Commuting.fixed_invariant (hc : Commuting s f) {i : ι} (hi : i ∈ s) :
    Invariant s f (fixed f i) := by
  intro j hj k x hx g
  by_cases he : i = j
  · subst j
    rw [hx k,hx g]
  rw [hc i hi j hj he,hx g]

theorem Simple.fixed_bot (hs : Simple s f) (ha : Active s f) (hc : Commuting s f)
    {i : ι} (hi : i ∈ s) : fixed f i = ⊥ := by
  apply (hs _ (hc.fixed_invariant hi)).resolve_right
  intro he
  apply ha i hi
  apply MonoidHom.ext
  intro g
  exact LinearEquiv.ext fun x => (show x ∈ fixed f i from he.symm ▸ Submodule.mem_top) g

theorem Simple.restrict_active (hs : Simple s f) (ha : Active s f) (hc : Commuting s f)
    {t : Finset ι} (ht : t ⊆ s) {U : Submodule K V} (hu : Invariant t f U) (hne : U ≠ ⊥) :
    Active t hu.restrict := by
  intro i hi he
  have hle : U ≤ fixed f i := fun x hx g =>
    (hu.restrict_apply hi g ⟨x,hx⟩).symm.trans
      (congrArg (fun p : G i →* (U ≃ₗ[K] U) => (p g ⟨x,hx⟩).val) he)
  exact hne (eq_bot_iff.mpr (hle.trans (hs.fixed_bot ha hc (ht hi)).le))

end GI.Linear.Family
