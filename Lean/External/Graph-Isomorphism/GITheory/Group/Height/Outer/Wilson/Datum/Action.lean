module

public import GITheory.Group.Height.Outer.Wilson.Datum.Basic
public import GITheory.Group.Height.Outer.Geck.Bruhat.Conjugation
public import GITheory.Group.Wilson.Action.Reflect
public import GITheory.Group.Wilson.Action.Scale

@[expose] public section

/-!
# Conjugation of relative root groups

The two simple reflections preserve the parameters. The torus
normalizes every root group. Induction together with the coordinate
action gives the permutation of all root groups. The fourth power
of the turn exchanges the positive and negative groups.
-/

namespace GI.Wilson

open Geck.Bruhat

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F} (hτ : Twist τ)

theorem conjSub_X_of_parameters (g : group τ) (i j : Fin 16)
    (he : ∀ a b, g.val * rootElt hτ i a b * g.val⁻¹ = rootElt hτ j a b) :
    conjSub g (X hτ i) = X hτ j := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,b,hx⟩ := (mem_X hτ i x).mp hx
    refine (mem_X hτ j _).mpr ⟨a,b,?_⟩
    change rootElt hτ j a b = g.val * x.val * g.val⁻¹
    rw [← hx,he]
  intro x hx
  obtain ⟨a,b,hx⟩ := (mem_X hτ j x).mp hx
  apply mem_conjSub.mpr
  refine (mem_X hτ i _).mpr ⟨a,b,?_⟩
  change rootElt hτ i a b = g.val⁻¹ * x.val * g.val
  rw [← hx,← he]
  simp [mul_assoc]

theorem conjSub_rho (i : Fin 16) :
    conjSub (reflectR τ) (X hτ i) = X hτ (rhoPerm i) :=
  conjSub_X_of_parameters hτ _ _ _ (rho_rootElt hτ i)

theorem conjSub_sigma (i : Fin 16) :
    conjSub (reflectS τ) (X hτ i) = X hτ (sigmaPerm i) :=
  conjSub_X_of_parameters hτ _ _ _ (sigma_rootElt hτ i)

theorem rootPerm_action (n : N τ) :
    ∀ i, conjSub n.val (X hτ i) = X hτ (rootPerm τ n i) := by
  refine N_induction τ (fun g => ∀ i, conjSub g.val (X hτ i) = X hτ (rootPerm τ g i))
    ?_ ?_ ?_ ?_ ?_ n
  · intro i
    rw [map_one,Equiv.Perm.one_apply]
    exact conjSub_one _
  · intro h hh i
    rw [rootPerm_H τ h hh,Equiv.Perm.one_apply]
    exact conjSub_eq_self (H_normalizes_X hτ i hh)
  · intro i
    rw [rootPerm_rhoN]
    exact conjSub_rho hτ i
  · intro i
    rw [rootPerm_sigmaN]
    exact conjSub_sigma hτ i
  intro g h hg hh i
  rw [Subgroup.coe_mul,conjSub_mul,hh,hg,map_mul,Equiv.Perm.mul_apply]

theorem datum_action (n : (datum hτ).N) (i : Fin 16) :
    conjSub n.val ((datum hτ).X i) = (datum hτ).X ((datum hτ).σ n i) :=
  rootPerm_action hτ n i

theorem turnPerm_four : ∀ i : Fin 16, (turnPerm ^ 4) i = i + 8 := by
  decide

theorem datum_turn_four (i : Fin 16) :
    conjSub (turnN τ ^ 4).val ((datum hτ).X i) = (datum hτ).X ((datum hτ).neg i) := by
  change conjSub _ (X hτ i) = X hτ (i+8)
  rw [rootPerm_action hτ,map_pow,rootPerm_turnN,turnPerm_four]

theorem datum_turn_opposite :
    conjSub (turnN τ ^ 4).val (datum hτ).U = (datum hτ).opposite := by
  simp only [Datum.U,Datum.opposite,conjSub_iSup,datum_turn_four hτ]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun i => iSup_le fun hi => le_iSup_of_le ((datum hτ).neg i) ?_
    exact le_iSup_of_le (fun hn => (datum_sign hτ i).mp hn hi) le_rfl
  refine iSup_le fun i => iSup_le fun hi => le_iSup_of_le ((datum hτ).neg i) ?_
  refine le_iSup_of_le ((datum_sign hτ i).mpr hi) ?_
  rw [datum_involutive hτ i]

theorem datum_opposite : ∃ g, conjSub g (datum hτ).U = (datum hτ).opposite :=
  ⟨_,datum_turn_opposite hτ⟩

end GI.Wilson
