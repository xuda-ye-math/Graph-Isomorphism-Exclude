module

public import GIReduce.Bound.Height.Meeting.Frame

@[expose] public section

/-!
# Costs of the common alignment frame

Each nontrivial slot inherits the rowwise potential decrease. The
remaining mass is charged once to its original index, even if the
selection test passed on both sides.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented.Cuts

open GI.Height GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} [DecidableEq G] (T : x.Cuts)

abbrev Column (a : x.Slots) := (T.factor a).range

theorem dummy (i : Fin 1) : Subsingleton (T.Column (.inr i)) := by
  constructor
  rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩
  exact Subtype.ext ((T.factor_dummy i g).trans (T.factor_dummy i h).symm)

theorem column_map (a : x.active) :
    (T.Column (.inl a)).map T.view = (T.slot a.val).range := by
  apply le_antisymm
  · rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨_,(T.factor_slot a g).symm⟩
  rintro _ ⟨g,rfl⟩
  obtain ⟨u,rfl⟩ := x.unpack.surjective g
  exact ⟨_,⟨u,rfl⟩,T.factor_slot a u⟩

def columnEquiv (a : x.active) : T.Column (.inl a) ≃* T.Child a.val :=
  ((T.Column (.inl a)).equivMapOfInjective T.view T.view_injective).trans
    ((MulEquiv.subgroupCongr (T.column_map a)).trans (T.slotEquiv a.val))

theorem column_cost {Φ : ℝ} (hp : T.Cheap Φ) (a : x.Slots) (hn : Nontrivial (T.Column a)) :
    potential (T.Column a) + 1/64 ≤ Φ := by
  cases a with
  | inr i => exact (not_nontrivial_iff_subsingleton.mpr (T.dummy i) hn).elim
  | inl i =>
    rw [potential.congr (T.columnEquiv i)]
    exact hp _ (T.columnEquiv i).injective.nontrivial

variable (A B : GeneratorCoset G)

theorem frame_mass :
    (T.frame A B).taskMass ≤ ∑ i, mass (T.Child i) := by
  apply (x.numbering.symm.sum_comp (fun a => mass (T.Column a))).le.trans
  have hd (i : Fin 1) : mass (T.Column (.inr i)) = 0 := by
    have := T.dummy i
    exact mass.zero _
  rw [Fintype.sum_sum_type,Finset.sum_eq_zero (fun i _ => hd i),add_zero]
  exact Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn (Finset.subset_univ _)
    (fun a _ => (mass.congr (T.columnEquiv a)).le) (fun _ _ _ => Nat.zero_le _)

theorem frame_order {M : ℕ}
    (h : ∀ i, Nat.clog 2 (Nat.card (T.Child i)) ≤ M) :
    (T.frame A B).maxLog ≤ M := by
  apply Finset.sup_le
  intro a _
  change Nat.clog 2 (Nat.card (T.Column (x.numbering.symm a))) ≤ M
  cases x.numbering.symm a with
  | inl i =>
    rw [Nat.card_congr (T.columnEquiv i).toEquiv]
    exact h _
  | inr i =>
    rw [Nat.card_eq_one_iff_unique.mpr ⟨T.dummy i,inferInstance⟩]
    exact Nat.zero_le _

theorem frame_drop {Φ : ℝ} (hp : T.Cheap Φ) (hm : 0 < (T.frame A B).taskMass) :
    (T.frame A B).taskPotential + 1/64 ≤ Φ := by
  apply le_sub_iff_add_le.mp
  exact (T.frame A B).positive_potential_le hm (fun i hi =>
    le_sub_iff_add_le.mpr (T.column_cost hp (x.numbering.symm i) hi))

end GI.Faithful.Linked.Presented.Cuts
