module

public import GIReduce.Bound.Height.Detect.Trials
public import GIReduce.Bound.Height.Detect.Letters
public import GITheory.Group.Height.Price

@[expose] public section

/-!
# Deterministic detection of natural alternating degree at least nine

The order screen, bounded three-cycle search, and short profile orbit
test are run on the given faithful permutation domain. Soundness
and completeness use only simplicity and perfectness.
-/

namespace GI.Height.Compute.Detect

open Service Tables.Fixed.Recognition

variable {G X : Type} [Group G] [IsSimpleGroup G] [Group.IsPerfect G]
    [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)

def recognize : Option ℕ :=
  match degree? (D.order s) (Fintype.card X + 2) with
  | none => none
  | some v =>
    if 9 ≤ v ∧ (trials D s hs v).data.any (test s v) then some v else none

omit [Group.IsPerfect G] in
theorem recognize_le {v : ℕ} (h : recognize D s hs = some v) : v ≤ Fintype.card X + 2 := by
  unfold recognize at h
  split at h
  · contradiction
  rename_i u he
  split at h
  · cases h
    exact (degree_spec he).2.1
  contradiction

theorem recognize_iff {v : ℕ} :
    recognize D s hs = some v ↔ 9 ≤ v ∧ Nonempty (G ≃* alternatingGroup (Fin v)) := by
  have : Finite G := Finite.of_injective _ D.faithful
  constructor
  · intro h
    unfold recognize at h
    split at h
    · contradiction
    rename_i u he
    split at h
    · rename_i hu
      cases h
      obtain ⟨hv,_,hc⟩ := degree_spec he
      rw [order_eq D s hs] at hc
      obtain ⟨g,_,hg⟩ := List.any_eq_true.mp hu.2
      exact ⟨hu.1,test_sound s hs hv hc hg⟩
    contradiction
  rintro ⟨hv,⟨e⟩⟩
  have hc : 2 * Nat.card G = v.factorial := by
    simpa only [Fintype.card_fin] using model_card
      (show 5 ≤ Fintype.card (Fin v) by rw [Fintype.card_fin]; omega) e
  have he := degree_of_eq (by omega : 5 ≤ v) (width D hc)
    ((congrArg (2 * ·) (order_eq D s hs)).trans hc)
  obtain ⟨g,hg,ht⟩ := (trials D s hs v).hits (Fin v) (by rw [Fintype.card_fin]; omega)
    (Fintype.card_fin _).le e
  rw [recognize,he]
  exact ite_eq_left ⟨hv,List.any_eq_true.mpr ⟨g,hg,test_complete s hs hv e ht⟩⟩

theorem recognize_eq {v : ℕ} :
    recognize D s hs = some v ↔ 9 ≤ v ∧ letters G = v := by
  rw [recognize_iff]
  constructor
  · rintro ⟨hv,⟨e⟩⟩
    exact ⟨hv,letters_eq (by omega) e⟩
  rintro ⟨hv,rfl⟩
  exact ⟨hv,(letters_mem (by omega : 5 ≤ letters G)).2⟩

theorem recognize_none : recognize D s hs = none ↔ letters G < 9 := by
  constructor
  · intro h
    by_contra! hn
    cases (h.symm.trans ((recognize_eq D s hs).mpr ⟨hn,rfl⟩))
  intro h
  cases he : recognize D s hs with
  | none => rfl
  | some v =>
    obtain ⟨hv,heq⟩ := (recognize_eq D s hs).mp he
    omega

end GI.Height.Compute.Detect

