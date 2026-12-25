module

public import GIReduce.Auxiliary.SingleExponential.Operators.Slices
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Inner

@[expose] public section

/-!
# The commutator sides have trivial field motion

The center stabilizer acts on the finite center field of a corner ring by
field automorphisms, an abelian group. The commutator subgroup of a slice of
the center stabilizer therefore fixes the center field. On such elements the
list test under the block permutation alone decides the simultaneous matches
under the genuine transports.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

section Motion

variable {F G I T : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)] (M : Motion F ρ C)
    [Finite F] [∀ i, Finite (C i)] [∀ i, IsSimpleRing (C i)]
    [Fintype T] {s : ℕ} (p : Recursion.Parts G s T) (d : Finset T)

omit [Finite F] in
/-- The commutator side of the center stabilizer lies in the field stabilizer. -/
theorem side_le_fieldStab (i : I) :
    (Centers.side p (ρ.stabilizer i) d).map (ρ.stabilizer i).subtype ≤ fieldStab M i := by
  rw [fieldStab_eq]
  refine Subgroup.map_mono ?_
  let _ : Field (Subalgebra.center F (C i)) := centerFieldOfSimple
  have : Finite (Subalgebra.center F (C i)) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  exact Centers.field_kernel p (ρ.stabilizer i) d (centerFieldHom M i)

end Motion

section Centers

variable {F G I T : Type} [Field F] [Group G] [Finite F] (B : CenterData F G I)
    [∀ i, IsSimpleRing (B.CornerRing i)]
    [Fintype T] {s : ℕ} (p : Recursion.Parts G s T) (d : Finset T)

/-- The commutator side fixes the center field of the semilinear center data. -/
theorem side_gamma (i : I) {g : G}
    (hg : g ∈ (Centers.side p (B.ρ.stabilizer i) d).map (B.ρ.stabilizer i).subtype) :
    ∃ q : B.ρ.act i g = i, ∀ t, B.γ q t = t := by
  obtain ⟨q, hq⟩ := side_le_fieldStab B.motion p d i hg
  exact ⟨q, gamma_of_fixed B q hq⟩

attribute [local instance] rowModule

variable {J Z R : Type} [Group J] [AddCommGroup R] [Module F R] (σ : RightAction J Z)

/-- On the commutator side the list test decides the simultaneous matches under the
genuine transports. -/
theorem side_solutions_iff (i : I) {g : G}
    (hg : g ∈ (Centers.side p (B.ρ.stabilizer i) d).map (B.ρ.stabilizer i).subtype)
    {L L' : Z → Submodule F (B.P i)} {v y : Rows F R (B.P i) Z}
    (hv : Rows.Presents v L) (hy : Rows.Presents y L') (h : J) :
    h ∈ (Rows.pair (A := B.CornerRing i) σ).solutions v y ↔
      ∃ q : B.ρ.act i g = i, ∃ a : (B.CornerRing i)ˣ,
        ∀ z w, w ∈ L (σ.act z h⁻¹) ↔ B.eval q a w ∈ L' z := by
  obtain ⟨q, hq⟩ := side_gamma B p d i hg
  rw [solutions_iff_eval B σ q hq hv hy h]
  exact ⟨fun e => ⟨q, e⟩, fun ⟨_, e⟩ => e⟩

end Centers

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
