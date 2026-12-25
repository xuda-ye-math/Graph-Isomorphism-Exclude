module

public import GIReduce.Bound.Height.Supported.Frame

@[expose] public section

/-!
# Mass and potential of the numbered restoration frame

An occupied slot has exactly the linked child as its image group.
Empty rows have no occupied slot. The extra slot for the top is
trivial. Thus each original row is charged at most once.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented.Late

open GI.Height GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {Φ : ℝ} (L : x.Late Φ)

abbrev Column (a : x.Slots) := (L.factor a).range

theorem dummy (i : Fin 1) : Subsingleton (L.Column (.inr i)) := by
  constructor
  rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩
  exact Subtype.ext ((L.factor_dummy i g).trans (L.factor_dummy i h).symm)

theorem column_map (a : x.active) :
    (L.Column (.inl a)).map L.view = (L.schedule.slot a.val).range := by
  apply le_antisymm
  · rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨_,(L.factor_slot a g).symm⟩
  rintro _ ⟨g,rfl⟩
  obtain ⟨u,rfl⟩ := x.unpack.surjective g
  exact ⟨_,⟨u,rfl⟩,L.factor_slot a u⟩

def columnEquiv (a : x.active) : L.Column (.inl a) ≃* L.schedule.links.Child a.val :=
  ((L.Column (.inl a)).equivMapOfInjective L.view L.view_injective).trans
    ((MulEquiv.subgroupCongr (L.column_map a)).trans (L.schedule.slotEquiv a.val))

theorem column_cost (a : x.Slots) (hn : Nontrivial (L.Column a)) :
    potential (L.Column a) + 1/64 ≤ Φ := by
  cases a with
  | inr i => exact (not_nontrivial_iff_subsingleton.mpr (L.dummy i) hn).elim
  | inl i =>
    rw [potential.congr (L.columnEquiv i)]
    exact L.schedule.child_cost _ (L.columnEquiv i).injective.nontrivial

variable (z : GeneratorCoset x.P.hull)

theorem frame_mass :
    (L.frame z).taskMass ≤ ∑ i, mass (L.schedule.links.Child i) := by
  apply (x.numbering.symm.sum_comp (fun a => mass (L.Column a))).le.trans
  have hd (i : Fin 1) : mass (L.Column (.inr i)) = 0 := by
    have := L.dummy i
    exact mass.zero _
  rw [Fintype.sum_sum_type,Finset.sum_eq_zero (fun i _ => hd i),add_zero]
  exact Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn (Finset.subset_univ _)
    (fun a _ => (mass.congr (L.columnEquiv a)).le) (fun _ _ _ => Nat.zero_le _)

theorem frame_order {M : ℕ}
    (h : ∀ i, Nat.clog 2 (Nat.card (L.schedule.links.Child i)) ≤ M) :
    (L.frame z).maxLog ≤ M := by
  apply Finset.sup_le
  intro a _
  change Nat.clog 2 (Nat.card (L.Column (x.numbering.symm a))) ≤ M
  cases x.numbering.symm a with
  | inl i =>
    rw [Nat.card_congr (L.columnEquiv i).toEquiv]
    exact h _
  | inr i =>
    rw [Nat.card_eq_one_iff_unique.mpr ⟨L.dummy i,inferInstance⟩]
    exact Nat.zero_le _

theorem frame_drop (hm : 0 < (L.frame z).taskMass) :
    (L.frame z).taskPotential + 1/64 ≤ Φ := by
  apply le_sub_iff_add_le.mp
  exact (L.frame z).positive_potential_le hm (fun i hi =>
    le_sub_iff_add_le.mpr (L.column_cost (x.numbering.symm i) hi))

end GI.Faithful.Linked.Presented.Late
