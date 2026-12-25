module

public import GITheory.Position.Batches.Terminal

@[expose] public section

/-!
# From a list of generators to the terminal derived subgroup

The subgroup type changes when a support condition is imposed. Attach
membership proofs to the same generator values, compute inside that type,
then forget the proofs. The restricted action still uses the original
permutation domain.
-/

namespace GI.Position.Batches

variable {S P : Type*} [Group S] (ρ : RightAction S P) (s : List S)

def internal : List (listGroup s) :=
  s.attach.map fun x => ⟨x.val,Subgroup.subset_closure x.property⟩

theorem internal_map : (internal s).map (listGroup s).subtype = s := by
  rw [internal, List.map_map]
  exact (List.attach_map_val (l := s) (f := id)).trans (List.map_id _)

theorem internal_generated : listGroup (internal s) = ⊤ := by
  apply Subgroup.map_injective (listGroup s).subtype_injective
  rw [← listGroup_map, internal_map, Subgroup.map_top, Subgroup.subtype_range]

theorem restricted_faithful (J : Subgroup S) (hρ : Function.Injective ρ.toPerm) :
    Function.Injective (ρ.comap J.subtype).toPerm :=
  fun _ _ he => Subtype.ext (hρ he)

variable [Fintype P] [DecidableEq P] [DecidableEq S] (ps : List P)

def terminalList : List S :=
  (NormalList.derived (ρ.comap (listGroup s).subtype) ps (internal s)
    (Fintype.card P * Fintype.card P)).map (listGroup s).subtype

variable (hρ : Function.Injective ρ.toPerm) (hps : ∀ p, p ∈ ps)
include hρ hps

theorem terminalList_correct : listGroup (terminalList ρ s ps) =
    terminal (listGroup s) (Fintype.card P * Fintype.card P) := by
  rw [terminalList, listGroup_map,
    NormalList.derived_correct _ _ _ (restricted_faithful ρ _ hρ) hps (internal_generated s)]
  rfl

theorem terminalList_length : (terminalList ρ s ps).length ≤ Fintype.card P * Fintype.card P := by
  rw [terminalList, List.length_map]
  simpa only [Nat.card_eq_fintype_card] using NormalList.derived_length
    (ρ.comap (listGroup s).subtype) ps (internal s) (restricted_faithful ρ _ hρ) hps
    (Fintype.card P * Fintype.card P)

end GI.Position.Batches
