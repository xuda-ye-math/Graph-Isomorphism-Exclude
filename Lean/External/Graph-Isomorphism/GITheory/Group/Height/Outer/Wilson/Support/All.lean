module

public import GITheory.Group.Height.Outer.Wilson.Support.Orbit
public import GITheory.Group.Height.Outer.Wilson.Support.Interval
public import GITheory.Group.Height.Outer.Wilson.Datum.Laws

@[expose] public section

/-!
# Commutator support and the concrete Bruhat decomposition

Orbit identities give commutator support on the positive side.
Conjugating by the longest Weyl element gives the same assertion
on the negative side. The simple roots now satisfy all Bruhat laws.
-/

namespace GI.Wilson

variable {F : Type*} [Field F] [CharP F 2] [Finite F] {τ : F ≃+* F} (hτ : Twist τ)

theorem comm_positive (i j : Fin 16) (hi : i.val < 8) (hj : j.val < 8) (h : i < j) :
    ⁅X hτ i,X hτ j⁆ ≤ ⨆ k, ⨆ _ : k.val < 8 ∧ i < k ∧ k < j, X hτ k := by
  refine Interval.commutator (X hτ) (fun k => k.val < 8) (orbitSet hτ)
    (orbit_closure hτ) ?_ i j hi hj h
  intro a b _ hb hab
  apply orbit_commutator hτ a b hb hab
  intro k ha hk
  exact le_iSup_of_le k (le_iSup_of_le ⟨by omega,ha,hk⟩ le_rfl)

private theorem after_eight (i : Fin 16) (hi : ¬ i.val < 8) : ∃ j : Fin 16, j.val < 8 ∧ j+8=i := by
  refine ⟨⟨i.val-8,by omega⟩,by simp; omega,?_⟩
  apply Fin.ext
  simp [Fin.val_add]
  omega

theorem comm_negative (i j : Fin 16) (hi : ¬ i.val < 8) (hj : ¬ j.val < 8) (h : i < j) :
    ⁅X hτ i,X hτ j⁆ ≤ ⨆ k, ⨆ _ : ¬ k.val < 8 ∧ i < k ∧ k < j, X hτ k := by
  obtain ⟨a,ha,rfl⟩ := after_eight i hi
  obtain ⟨b,hb,rfl⟩ := after_eight j hj
  have hs (u : Fin 16) (hu : u.val < 8) : (u+8).val = u.val+8 := by
    rw [Fin.val_add]
    exact Nat.mod_eq_of_lt (by change u.val + 8 < 16; omega)
  have hab : a < b := by
    have h₁ := hs a ha
    have h₂ := hs b hb
    omega
  let f := (MulAut.conj (turnN τ ^ 4).val).toMonoidHom
  have he (k : Fin 16) : (X hτ k).map f = X hτ (k+8) := datum_turn_four hτ k
  have hm := Subgroup.map_mono (f := f) (comm_positive hτ a b ha hb hab)
  rw [Subgroup.map_commutator,he,he] at hm
  refine hm.trans ?_
  simp only [Subgroup.map_iSup,he]
  refine iSup_le fun k => iSup_le fun hk => le_iSup_of_le (k+8) ?_
  have h₁ := hs a ha
  have h₂ := hs b hb
  have h₃ := hs k hk.1
  exact le_iSup_of_le (by omega : ¬ (k+8).val < 8 ∧ a+8 < k+8 ∧ k+8 < b+8) le_rfl

theorem datum_support (i : (datum hτ).simple) (j : Fin 16)
    (hj : (datum hτ).pos j) (hne : j ≠ i.val) :
    ⁅(datum hτ).X i,(datum hτ).X j⁆ ≤ (datum hτ).rest i := by
  have hi : i.val.val < 8 := datum_simple_pos hτ i
  change j.val < 8 at hj
  change ⁅X hτ i.val,X hτ j⁆ ≤ ⨆ k, ⨆ _ : k.val < 8, ⨆ _ : k ≠ i.val, X hτ k
  rcases lt_or_gt_of_ne hne with h|h
  · rw [Subgroup.commutator_comm]
    refine (comm_positive hτ j i.val hj hi h).trans ?_
    refine iSup_le fun k => iSup_le fun hk => le_iSup_of_le k ?_
    exact le_iSup_of_le hk.1 (le_iSup_of_le hk.2.2.ne le_rfl)
  refine (comm_positive hτ i.val j hi hj h).trans ?_
  refine iSup_le fun k => iSup_le fun hk => le_iSup_of_le k ?_
  exact le_iSup_of_le hk.1 (le_iSup_of_le hk.2.1.ne' le_rfl)

theorem bruhat_laws : (datum hτ).Laws := datum_laws_of_support hτ (datum_support hτ)

theorem bruhat_cells : (datum hτ).Cells := datum_cells_of_support hτ (datum_support hτ)

end GI.Wilson
