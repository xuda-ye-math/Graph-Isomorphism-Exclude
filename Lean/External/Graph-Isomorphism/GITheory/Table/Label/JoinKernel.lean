module

public import GITheory.Table.Label.Join

@[expose] public section

/-!
# Kernel of a disjoint union of marked actions

The choice of marks does not enter the action kernel.
-/

namespace GI.Tables.Label.Marking

open Join

variable {H : Type} [Group H] (A B : Marking H)

theorem join_kernel :
    (A.join B).points.toPerm.ker = A.points.toPerm.ker ⊓ B.points.toPerm.ker := by
  ext g
  change g ∈ (action A.points B.points).toPerm.ker ↔ _
  rw [Subgroup.mem_inf,RightAction.ker_iff_fixed,RightAction.ker_iff_fixed,
    RightAction.ker_iff_fixed]
  constructor
  · intro hg
    exact ⟨fun x => left_injective B.n ((act_left _ _ x g).symm.trans (hg _)),
      fun y => right_injective A.n ((act_right _ _ y g).symm.trans (hg _))⟩
  rintro ⟨h₁,h₂⟩ z
  rcases Join.cases z with ⟨x,rfl⟩|⟨y,rfl⟩
  · rw [act_left,h₁]
  rw [act_right,h₂]

theorem singleton_kernel (ρ : RightAction H (Fin 1)) : ρ.toPerm.ker = ⊤ :=
  top_unique (fun g _ => (ρ.ker_iff_fixed g).mpr fun _ => Subsingleton.elim _ _)

end GI.Tables.Label.Marking
