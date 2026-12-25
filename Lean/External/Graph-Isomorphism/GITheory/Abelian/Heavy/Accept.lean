module

public import GITheory.Abelian.Heavy.Bounds
public import GITheory.Group.Height.Sections
public import GITheory.Group.Semisimple.CentralProjection
public import GITheory.Group.Services.Factors

@[expose] public section

/-!
# The intrinsic large-factor test

A perfect normal subgroup is tested by its interaction with normal
subgroups of the ambient group. The separation property says that every
normal subgroup either contains the candidate or centralizes it. This
form of the test will be related to the terminal derived subgroups of
the preimages of the minimal normal factors modulo the solvable radical.
The center is charged by the same integral additive mass as the quotient.
-/

namespace GI.Abelian.Heavy

open GI.Height Subgroup

variable {K : Type} [Group K] [Finite K] {E : Subgroup K} [E.Normal]

structure Accept (E : Subgroup K) [E.Normal] : Prop where
  perfect : Group.IsPerfect E
  separation : ∀ N : Subgroup K, N.Normal → E ≤ N ∨ N ≤ centralizer (E : Set K)
  strict : 2 * (mass (K ⧸ E) + mass (center E)) < mass (E ⧸ center E)

namespace Accept

variable (h : Accept E)

theorem split (E : Subgroup K) [E.Normal] :
    mass K = mass (K ⧸ E) + mass (center E) + mass (E ⧸ center E) := by
  have a := mass.quotient E
  have b := mass.quotient (center E)
  omega

include h

theorem half : 2 * mass (K ⧸ E) < mass K := by
  have := h.strict
  have := split E
  omega

theorem large : mass K < 2 * mass E := by
  have := h.half
  have := mass.quotient E
  omega

theorem dominates : mass (K ⧸ E) < mass (E ⧸ center E) := by
  have := h.strict
  omega

theorem nontrivial : E ≠ ⊥ := by
  intro he
  have := h.large
  rw [he, mass.zero (⊥ : Subgroup K)] at this
  omega

theorem nonsolvable : ¬ Group.IsSolvable E := by
  have := h.perfect
  have : Nontrivial E := E.nontrivial_iff_ne_bot.mpr h.nontrivial
  exact Group.IsPerfect.not_isSolvable E

theorem central_soluble (N : Subgroup K) [N.Normal] [Group.IsSolvable N] :
    N ≤ centralizer (E : Set K) :=
  (h.separation N inferInstance).resolve_left (fun le => h.nonsolvable
    (Group.isSolvable_of_isSolvable_injective (inclusion_injective le)))

end Accept
end GI.Abelian.Heavy
