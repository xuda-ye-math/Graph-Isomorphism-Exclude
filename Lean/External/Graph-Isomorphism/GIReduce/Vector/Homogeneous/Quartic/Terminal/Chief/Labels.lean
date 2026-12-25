module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Order

@[expose] public section

/-!
# Line labels ignore elements acting trivially on vectors

On fixed slots the action on the embedded matrix algebra determines
the lift up to a scalar. A scalar fourth power preserves each basis
line, including in small characteristic.
-/

namespace GI.Vector.Coordinates.Join.Quartic

open GI.FiniteAlgebra GI.Vector.Affine.Frame Equiv Module

variable {F G U X J : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {ρ : LinearRight F G U} {π : G →* Perm X}
    (S : Decompose.System ρ (extend π J) V)
    (L : ∀ j, LineBasis (projectiveFour (line S j).toProjectiveRight))

theorem invisible_line {g : G} (hg : ∀ v, ρ.act g v = v) (j : J) (i : (L j).I) :
    (L j).labels.act i g = i := by
  have h : g ∈ (line S j).toProjectiveRight.conjugation.left.ker := by
    apply (ChiefSection.in_kernel _ _).mpr
    intro a
    apply S.hi (.inr j)
    exact (S.realizes g (.inr j) a).trans (Chief.invisible_end ρ hg _)
  obtain ⟨c,hc⟩ := (ChiefSection.in_kernel_iff _ _).mp h
  obtain ⟨b,hb⟩ := (L j).moves_label i g
  apply (L j).unique b (c ^ 4)
  rw [← hb,projectiveFour_act]
  exact (Normalized.fourth_scale _ (LinearEquiv.refl F _) c hc _).trans
    (by simp [fourth])

theorem invisible_label {g : G} (hg : ∀ v, ρ.act g v = v) (i : Label S L) :
    (labels S L).act i g = i := by
  funext x
  cases x with
  | inl _ => rfl
  | inr j => exact invisible_line S L hg j (i (.inr j))

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Affine.Frame.{0,0} p P d}
    [Algebra N.powerBase.K F] {τ : N.G →* Perm X}
    (D : Decompose.System (FourthPower.change F N.powerBase.representation) (extend τ J) V)
    (B : ∀ j, LineBasis (projectiveFour (line D j).toProjectiveRight))
    [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [∀ i, Module.Finite F (V i)] [Nontrivial N.V]

theorem relative_fixed (h : Fintype.card (scheme D B).family.I ≤ N.dimension^132) :
    N.action.left.ker ≤ ((scheme D B).family.chartOver h).labels.toPerm.ker := by
  intro g hg
  have hi : N.powerBase.representation.act g⁻¹ = LinearMap.id :=
    LinearMap.ext ((N.action.left_eq_one _).mp (N.action.left.ker.inv_mem hg))
  have hid : ∀ v, (FourthPower.change F N.powerBase.representation).act g⁻¹ v = v := by
    intro v
    change ((N.powerBase.representation.act g⁻¹).baseChange F) v = v
    rw [hi,LinearMap.baseChange_id]
    rfl
  apply Perm.ext
  intro i
  let A := (scheme D B).family
  apply A.numbering.injective
  exact (A.relabel_eq A.numbering i g⁻¹).trans (invisible_label D B hid (A.numbering i))

end GI.Vector.Coordinates.Join.Quartic
