module

public import GITheory.Table.Label.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Distinct labels force bijections

Two successful entries for the same element share a row exactly when
they share a column. Incidence on both sides therefore defines a full
bijection. In particular unequal list lengths can be rejected before
any recursive work.
-/

namespace GI.Tables.Label

variable {H I J : Type*} [Group H] {M : Subgroup H} {g : H}
    {L : Side H I} {R : Side H J} {T : I → J → Set H}
    (hl : L.Distinct M) (hr : R.Distinct M) (hm : Moves L R T M)

include hl hr hm

theorem coincide {i i' : I} {j j' : J} (hi : i ∈ L.rows) (hi' : i' ∈ L.rows)
    (hj : j ∈ R.rows) (hj' : j' ∈ R.rows) (h : g ∈ T i j) (h' : g ∈ T i' j') :
    i = i' ↔ j = j' := by
  have he := (hm hi hj h).transport (hm hi' hj' h')
  constructor
  · rintro rfl
    exact hr.2 hj hj' (he.mp (Same.refl _ _))
  · rintro rfl
    exact hl.2 hi hi' (he.mpr (Same.refl _ _))

theorem match_equiv (hg : g ∈ Match L R T) :
    ∃ e : Fin L.rows.length ≃ Fin R.rows.length,
      ∀ i, g ∈ T (L.rows.get i) (R.rows.get (e i)) := by
  have hi (i : Fin L.rows.length) :
      ∃ j : Fin R.rows.length, g ∈ T (L.rows.get i) (R.rows.get j) := by
    obtain ⟨y,hy,he⟩ := hg.1 _ (List.get_mem _ i)
    obtain ⟨j,rfl⟩ := List.get_of_mem hy
    exact ⟨j,he⟩
  choose f hf using hi
  have hin : Function.Injective f := by
    intro i j he
    exact hl.1.get_inj_iff.mp ((coincide hl hr hm (List.get_mem _ i) (List.get_mem _ j)
      (List.get_mem _ _) (List.get_mem _ _) (hf i) (hf j)).mpr (congrArg R.rows.get he))
  have hsu : Function.Surjective f := by
    intro j
    obtain ⟨x,hx,he⟩ := hg.2 _ (List.get_mem _ j)
    obtain ⟨i,rfl⟩ := List.get_of_mem hx
    exact ⟨i, hr.1.get_inj_iff.mp ((coincide hl hr hm (List.get_mem _ i) (List.get_mem _ i)
      (List.get_mem _ _) (List.get_mem _ j) (hf i) he).mp rfl)⟩
  exact ⟨Equiv.ofBijective f ⟨hin,hsu⟩, hf⟩

theorem lengths (hg : g ∈ Match L R T) : L.rows.length = R.rows.length := by
  obtain ⟨e, _⟩ := match_equiv hl hr hm hg
  simpa only [Fintype.card_fin] using Fintype.card_congr e

theorem mismatch (he : L.rows.length ≠ R.rows.length) : Match L R T = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h => he (lengths hl hr hm h)

end GI.Tables.Label
