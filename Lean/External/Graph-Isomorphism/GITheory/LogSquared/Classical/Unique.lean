module

public import GITheory.LogSquared.Classical.Reconstruct

@[expose] public section

/-!
# Independence of representative matrices

An aligned homomorphism, if one exists, makes every alignment into
a correct system of commutator values. The walk is consequently
independent of each individual choice of nonzero scalar.
-/

namespace GI.LogSquared.Classical.Natural
open GI.FiniteAlgebra Words

variable {K G J V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group G] [Group J] {Q : ProjectiveRight K J V} {π : G →* J}

theorem exact_comms {r : G → (V ≃ₗ[K] V)} {ρ : G →* (V ≃ₗ[K] V)}
    (hr : ∀ g, Align Q π g (r g)) (hρ : ∀ g, Align Q π g (ρ g)) : Correct r ρ := by
  let σ : G →* pullback Q π :=
    ((MonoidHom.id G).prod ρ).codRestrict _ hρ
  let a : G → pullback Q π := fun g => ⟨(g,r g),hr g⟩
  intro x y
  have e := congrArg (second Q π) (recover (forget Q π) (central Q π)
    σ (fun _ => rfl) a (fun _ => rfl) x y)
  rw [map_commutatorElement] at e
  exact e

variable [Group.IsPerfect G]

theorem unique {ρ τ : G →* (V ≃ₗ[K] V)}
    (hρ : ∀ g, Align Q π g (ρ g)) (hτ : ∀ g, Align Q π g (τ g)) : ρ = τ := by
  have ht : (⊤ : Subgroup G) ≤ ρ.eqLocus τ := by
    rw [← Group.IsPerfect.commutator_eq_top,commutator_eq_closure,Subgroup.closure_le]
    intro g hg
    obtain ⟨x,y,rfl⟩ := mem_commutatorSet_iff.mp hg
    exact (exact_comms hρ hρ x y).symm.trans (exact_comms hρ hτ x y)
  exact MonoidHom.ext fun g => ht (Subgroup.mem_top g)

variable [Fintype G] [DecidableEq G]

omit [Group.IsPerfect G] in
theorem independent {r t : G → (V ≃ₗ[K] V)} {ρ : G →* (V ≃ₗ[K] V)}
    (hr : ∀ g, Align Q π g (r g)) (ht : ∀ g, Align Q π g (t g))
    (hρ : ∀ g, Align Q π g (ρ g)) (s : List G) : values r s = values t s := by
  have he : seeds r s = seeds t s := by
    unfold seeds
    apply congrArg (fun f => s.flatMap f)
    funext x
    apply congrArg (fun f => s.map f)
    funext y
    exact Prod.ext rfl ((exact_comms hr hρ x y).trans (exact_comms ht hρ x y).symm)
  rw [values,values,he]

end GI.LogSquared.Classical.Natural
