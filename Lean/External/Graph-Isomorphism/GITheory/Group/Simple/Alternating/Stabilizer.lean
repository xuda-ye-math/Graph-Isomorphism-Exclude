module

public import GITheory.Group.Simple.Alternating.Pair

@[expose] public section

/-!
# Alternating subgroups supported on a prescribed set

Relabeling the selected letters identifies the support subgroup with
the alternating group of the corresponding degree. In particular a
point stabilizer is the alternating group on one fewer letter.
-/

namespace GI.Alternating

open Equiv

variable {X : Type*} [Fintype X] [DecidableEq X]

abbrev onLetters (s : Finset X) := (alternatingGroup.ofSubtype s).range

theorem mem_onLetters {s : Finset X} {g : alternatingGroup X} :
    g ∈ onLetters s ↔ g.val.support ⊆ s :=
  alternatingGroup.mem_range_ofSubtype_iff s g

noncomputable def onLettersEquiv (s : Finset X) {n : ℕ} (hn : s.card = n) :
    onLetters s ≃* alternatingGroup (Fin n) :=
  (MonoidHom.ofInjective (alternatingGroup.ofSubtype_injective (s := s))).symm.trans
    (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hn)).altCongrHom

theorem stabilizer_eq (x : X) :
    MulAction.stabilizer (alternatingGroup X) x = onLetters (Finset.univ.erase x) := by
  ext g
  rw [MulAction.mem_stabilizer_iff, mem_onLetters, Finset.subset_erase, Perm.notMem_support]
  exact ⟨fun h => ⟨Finset.subset_univ _, h⟩, fun h => h.2⟩

theorem right_stabilizer_eq (x : X) :
    (RightAction.ofPerm (alternatingGroup X).subtype).stabilizer x =
      MulAction.stabilizer (alternatingGroup X) x := by
  ext g
  change g.val.symm x = x ↔ g.val x = x
  rw [g.val.symm_apply_eq, eq_comm]

noncomputable def stabilizerEquiv (x : X) :
    MulAction.stabilizer (alternatingGroup X) x ≃* alternatingGroup (Fin (Nat.card X - 1)) :=
  (MulEquiv.subgroupCongr (stabilizer_eq x)).trans
    (onLettersEquiv _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Nat.card_eq_fintype_card]))

noncomputable def rightStabilizerEquiv (x : X) :
    (RightAction.ofPerm (alternatingGroup X).subtype).stabilizer x ≃*
      alternatingGroup (Fin (Nat.card X - 1)) :=
  (MulEquiv.subgroupCongr (right_stabilizer_eq x)).trans (stabilizerEquiv x)

end GI.Alternating
