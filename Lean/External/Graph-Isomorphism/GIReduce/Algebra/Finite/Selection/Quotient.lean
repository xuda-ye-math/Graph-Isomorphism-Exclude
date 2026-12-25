module

public import GIReduce.Algebra.Finite.Selection.Stage

@[expose] public section

/-!
# Chief sections above the terminal derived subgroup

At every selector stage the quotient by the scalar subgroup is
solvable. A chief section above it is abelian even when the
permutation cover itself has nonsolvable composition factors.
-/

namespace GI.FiniteAlgebra.Dispatch.Frame.Stage

open Subgroup Solvable

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] {N : Frame p P}
    (X : N.Stage) [X.A.Normal]

theorem quotient_solvable : Group.IsSolvable (N.G ⧸ X.A) := by
  refine ⟨Fintype.card P * Fintype.card P,?_⟩
  rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective X.A),Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk']
  exact X.residual

variable {D : Subgroup N.G} [D.Normal]

theorem section_bound (hd : ChiefStep X.A D) : ⁅D,D⁆ ≤ X.A := by
  have := X.quotient_solvable
  let _ := ChiefStep.section_normal (B := X.A) (U := D)
  have ha := hd.section_minimal.abelian_of_solvable
  have he : ⁅D,D⁆.map (QuotientGroup.mk' X.A) = ⊥ := by
    rw [map_commutator,commutator_eq_bot_iff_le_centralizer,
      le_centralizer_iff_isMulCommutative]
    exact ha
  exact ((Subgroup.map_eq_bot_iff _).mp he).trans (QuotientGroup.ker_mk' X.A).le

theorem layer_of_chief (hd : ChiefStep X.A D) (hc : X.A ≤ N.central D)
    (hn : ¬ D ≤ N.central D) : Layer N.imageMap X.A D := by
  have := N.central_normal D
  have he := (hd.gap _ inferInstance (le_inf hd.strict.le hc) inf_le_left).resolve_right
    (fun h => hn (h.ge.trans inf_le_right))
  refine ⟨hd.strict.le,hc,?_,he.le⟩
  rw [← map_commutator]
  exact Subgroup.map_mono (X.section_bound hd)

end GI.FiniteAlgebra.Dispatch.Frame.Stage
