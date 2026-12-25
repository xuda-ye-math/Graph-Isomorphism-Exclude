module

public import GIReduce.Bound.Height.Rows.Potential

@[expose] public section

/-!
# Summing disjoint rows

The total mass of all the inner row groups is bounded by the mass
of the original task. Each active simple coordinate is counted
exactly once, even when the aligned group splits the positions of
one slot into many orbits.
-/

namespace GI.Height.mass

theorem pi_family {I : Type} [Fintype I] (B : I → Type) [∀ i, Group (B i)] [∀ i, Finite (B i)] :
    mass (∀ i, B i) = ∑ i, mass (B i) := by
  let P (J : Type) [Fintype J] : Prop := ∀ (C : J → Type) [∀ i, Group (C i)] [∀ i, Finite (C i)],
    mass (∀ i, C i) = ∑ i, mass (C i)
  suffices P I from this B
  apply Fintype.induction_empty_option
  · intro J K _ e ih C _ _
    let := Fintype.ofEquiv K e.symm
    let f : (∀ i, C i) ≃* (∀ i, C (e i)) :=
      { (Equiv.piCongrLeft C e).symm with map_mul' := fun _ _ => rfl }
    rw [mass.congr f,ih (fun i => C (e i))]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · intro C _ _
    rw [mass.zero]
    simp
  intro J _ ih C _ _
  let f : (∀ i, C i) ≃* C none × (∀ i : J, C (some i)) :=
    { Equiv.piOptionEquivProd (β := C) with map_mul' := fun _ _ => rfl }
  rw [mass.congr f,mass.prod,ih (fun i => C (some i)),Fintype.sum_option]

end GI.Height.mass

namespace GI.Faithful.Ordinary.Frame

open GI.Height

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

noncomputable def activeMass := ∑ a : F.Active b, mass (F.Atom a.val)

theorem slot_mass (i : Fin F.m) :
    ∑ t : (F.factors i).Index, mass (F.Atom ⟨i,t⟩) ≤ mass (F.Part i) := by
  have he := mass.pi_family (F.factors i).target
  exact he.ge.trans ((mass.congr (F.factorProduct i)).ge.trans
    ((mass.mono (commutator (F.Residual i))).trans (mass.mono (F.Residual i))))

theorem axis_mass : ∑ a : F.Axis, mass (F.Atom a) ≤ F.taskMass := by
  change ∑ a : Σ i : Fin F.m, (F.factors i).Index, mass (F.Atom a) ≤ F.taskMass
  rw [Fintype.sum_sigma]
  exact Finset.sum_le_sum (fun i _ => F.slot_mass i)

theorem active_mass : F.activeMass b ≤ F.taskMass := by
  apply le_trans _ F.axis_mass
  exact Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
    (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)

theorem both_mass : F.activeMass false + F.activeMass true ≤ F.taskMass := by
  have he := Fintype.sum_fiberwise F.axisLate (fun a => mass (F.Atom a))
  rw [Fintype.sum_bool] at he
  exact (Nat.add_comm _ _).le.trans (he.le.trans F.axis_mass)

namespace RowSource

variable {F} (x : F.RowSource) (h : x.Contains b)

theorem sum_inner : ∑ r, mass (x.core b r h) = F.activeMass b := by
  unfold activeMass
  rw [← Fintype.sum_fiberwise (x.rowOf b)]
  apply Finset.sum_congr rfl
  intro r _
  rw [x.core_mass,Nat.card_eq_fintype_card (α := x.Orbit b r)]
  rw [← Finset.card_univ,← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun a _ => (mass.congr (x.align b r a)).symm

theorem sum_rows {C : ℕ} (hm : ∀ r, mass (x.P b r) ≤ C * mass (x.core b r h)) :
    ∑ r, mass (x.P b r) ≤ C * F.activeMass b := by
  rw [← x.sum_inner b h,Finset.mul_sum]
  exact Finset.sum_le_sum (fun r _ => hm r)

theorem total_rows {C : ℕ} (hm : ∀ r, mass (x.P b r) ≤ C * mass (x.core b r h)) :
    ∑ r, mass (x.P b r) ≤ C * F.taskMass :=
  (x.sum_rows b h hm).trans (Nat.mul_le_mul_left _ (F.active_mass b))

end RowSource
end GI.Faithful.Ordinary.Frame
