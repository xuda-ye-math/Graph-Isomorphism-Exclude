module

public import GITheory.Group.Wilson.Action.Triangular.Datum
public import GITheory.Group.Height.Outer.Wilson.Datum.Action
public import GITheory.Group.Height.Outer.Wilson.Datum.RankOne
public import GITheory.Group.Wilson.Action.Dihedral.NormalForm
public import GITheory.Group.Height.Outer.Geck.Bruhat.Cells

@[expose] public section

/-!
# Bruhat laws from commutator support

The rank-one identities and generation give a Bruhat decomposition
once commutator support is known. Disjointness of the two unipotent
groups is a separate input to the separation result.
-/

namespace GI.Wilson

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F} (hτ : Twist τ)

theorem datum_laws
    (support : ∀ (i : (datum hτ).simple) (j : Fin 16),
      (datum hτ).pos j → j ≠ i.val → ⁅(datum hτ).X i,(datum hτ).X j⁆ ≤ (datum hτ).rest i)
    (rank_one : ∀ (i : (datum hτ).simple) (x : group τ),
      x ∈ (datum hτ).X ((datum hτ).neg i) → x ≠ 1 →
      ∃ a ∈ (datum hτ).X i, ∃ h ∈ (datum hτ).H, ∃ b ∈ (datum hτ).X i,
        x = a * ((datum hτ).rep i).val * h * b) :
    (datum hτ).Laws where
  involutive := datum_involutive hτ
  sign := datum_sign hτ
  simple_pos := datum_simple_pos hτ
  H_le := H_le_N τ
  kernel := rootPerm_kernel hτ
  perm_neg := rootPerm_neg τ
  action := datum_action hτ
  stabilizer := rootPerm_stabilizer hτ
  flip := datum_flip hτ
  preserve := datum_preserve hτ
  support := support
  rank_one := rank_one

variable [Finite F]

theorem datum_laws_of_support
    (support : ∀ (i : (datum hτ).simple) (j : Fin 16),
      (datum hτ).pos j → j ≠ i.val → ⁅(datum hτ).X i,(datum hτ).X j⁆ ≤ (datum hτ).rest i) :
    (datum hτ).Laws :=
  datum_laws hτ support (datum_rank_one hτ)

theorem datum_cells_of_support
    (support : ∀ (i : (datum hτ).simple) (j : Fin 16),
      (datum hτ).pos j → j ≠ i.val → ⁅(datum hτ).X i,(datum hτ).X j⁆ ≤ (datum hτ).rest i) :
    (datum hτ).Cells :=
  (datum hτ).cells (datum_laws_of_support hτ support) (datum_generated hτ)

theorem datum_separated_of_disjoint (hd : Disjoint (datum hτ).opposite (datum hτ).U) :
    (datum hτ).Separated :=
  ⟨X_ne_bot hτ,fun _ hi => hd.mono_left ((datum hτ).X_le_opposite hi)⟩

end GI.Wilson
