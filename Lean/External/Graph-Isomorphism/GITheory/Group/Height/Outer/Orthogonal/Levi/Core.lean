module

public import GITheory.Group.Height.Outer.Orthogonal.Levi.Layer
public import GITheory.Group.Height.Outer.Orthogonal.Levi.Regular

@[expose] public section

/-!
# Maximality of the translation p-subgroup at the axis

The fixed vector of a Sylow subgroup has an orbit under the full
orthogonal group of the complement. Every vector in that orbit is
fixed by the given p-subgroup. Irreducibility makes its action on
the middle layer trivial, even when the derived Levi component by
itself has a smaller orbit.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal Subgroup

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    {R : QuadraticForm F Z}

namespace Levi

variable (M : Subgroup (Omega R))

def orbitFixed : Submodule F Z where
  carrier := {x | ∀ k : Z ≃ₗ[F] Z, k ∈ group R → ∀ g ∈ M, layer g (k x) = k x}
  zero_mem' := by
    intro k _ g _
    rw [map_zero, map_zero]
  add_mem' := by
    intro x y hx hy k hk g hg
    rw [map_add, map_add, hx k hk g hg, hy k hk g hg]
  smul_mem' := by
    intro a x hx k hk g hg
    rw [map_smul, map_smul, hx k hk g hg]

theorem orbit_stable (k : Z ≃ₗ[F] Z) (hk : k ∈ group R)
    (x : Z) (hx : x ∈ orbitFixed M) : k x ∈ orbitFixed M :=
  fun b hb => hx (b*k) ((group R).mul_mem hb hk)

theorem orbit_mem (hp : IsPGroup (ringChar F) M)
    (hn : axis R ≤ normalizer (M : Set (Omega R))) (S : Sylow (ringChar F) (Omega R))
    (hs : ∀ g ∈ S.toSubgroup, g.val (left F Z) = left F Z)
    (x : Z) (hx : ∀ g ∈ S.toSubgroup, layer g x = x) : x ∈ orbitFixed M := by
  intro k hk g hg
  have he := hx (changeFrame hk g) (change_contained M hp hn S hs hk ⟨g,hg,rfl⟩)
  have h := congrArg Prod.snd (change_apply hk g ((0,0),x))
  change k (layer (changeFrame hk g) x) = layer g (k x) at h
  exact h.symm.trans (congrArg k he)

end Levi

open Levi

theorem axis_max [Finite F] [Finite Z] (hr : Regular R) (M : Subgroup (Omega R))
    (hp : IsPGroup (ringChar F) M) (hn : axis R ≤ normalizer (M : Set (Omega R)))
    (S : Sylow (ringChar F) (Omega R))
    (hs : ∀ g ∈ S.toSubgroup, g.val (left F Z) = left F Z) :
    M ≤ H hr := by
  obtain ⟨x,hx,he⟩ := layer_fixed hr S hs
  have hx' := orbit_mem M hp hn S hs x he
  have ht := (hr.irreducible (orbitFixed M) (orbit_stable M)).resolve_left
    (fun h => hx ((Submodule.eq_bot_iff _).mp h x hx'))
  intro g hg
  have hf := hs g (contained M hp hn S hs hg)
  apply (Recognize.mem_translations hr g).mpr
  refine ⟨hf,fun v hv => ?_⟩
  have hm : v.2 ∈ orbitFixed M := by rw [ht]; exact Submodule.mem_top
  exact (layer_eq hf hv).trans (hm 1 (group R).one_mem g hg)

end GI.Height.OuterBudget.Quad
