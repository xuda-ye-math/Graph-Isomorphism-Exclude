module

public import GIReduce.LogSquared.Positions.TreePassiveSelected

@[expose] public section

/-!
# Test a strict Sylow normalizer step using the current generators
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace Normalizers
open GI.Service GI.Supplement
variable {G X : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
    (D : Domain G X) (K : Subgroup G) (pick : Chooser K)

/-- The required subgroup routine works inside the group of the current
generators. Only prime arguments need a normalizer computation. -/
abbrev Routine :=
  ∀ (s : List G) (p : ℕ), p.Prime →
    {l : List (listGroup s) // listGroup l = nested K pick (listGroup s) p}

variable (R : Routine K pick) (s : List G) (p : ℕ)

def probe :=
  if hp : p.Prime then D.reduce ((R s p hp).val.map (listGroup s).subtype)
  else s

theorem probe_eq : listGroup (probe D K pick R s p) = step K pick (listGroup s) p := by
  by_cases hp : p.Prime
  · rw [probe,dite_eq_left hp,Domain.reduce_eq,listGroup_map,(R s p hp).property,
      step,ite_eq_left hp]
  · rw [probe,dite_eq_right hp,step,ite_eq_right hp]

def decreases (s l : List G) := s.any (fun g => !(D.member l g))

theorem decreases_iff (l : List G) (hl : listGroup l ≤ listGroup s) :
    decreases D s l ↔ listGroup l ≠ listGroup s := by
  simp only [decreases,List.any_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨g,hg,hn⟩ he
    exact hn ((D.member_iff l g).mpr (he.symm ▸ (show g ∈ listGroup s from Subgroup.subset_closure hg)))
  · intro hn
    by_contra! he
    exact hn (le_antisymm hl ((Subgroup.closure_le _).mpr (fun g hg => (D.member_iff l g).mp (he g hg))))

end Normalizers

end Passive

end Mixed
end GI.LogSquared.Positions
end

