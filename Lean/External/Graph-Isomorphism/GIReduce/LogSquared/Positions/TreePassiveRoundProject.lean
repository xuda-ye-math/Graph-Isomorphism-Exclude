module

public import GIReduce.LogSquared.Positions.TreePassiveRoundBridge

@[expose] public section

/-!
# Project the entire transporter and compress its generators on the old domain
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup
variable {B X Q : Type} [Group B] [Group X] [Group Q] (π : B →* Q) (η : X →* Q)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service Module
variable {Y : Type} [Fintype Y] [DecidableEq Y] [DecidableEq B]
    (dom : Domain B Y) (he : Surjective η)

def backList (a : Option (GeneratorCoset (bridge π η))) :=
  retain dom.ρ dom.points (Dispatch.Result.shift (back π η) 1 a)

theorem backList_short (a : Option (GeneratorCoset (bridge π η))) :
    BudgetTest.Short (backList π η dom a) := by
  let _ : Finite B := Finite.of_injective _ dom.faithful
  intro c hc
  obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp hc
  exact (compressWith_order
    (GI.Sift.fastMember_correct dom.ρ dom.faithful dom.points dom.covers)
    w.generators).trans (Subgroup.card_le_card_group _)

include he in
theorem backList_exact {S : Set B} (a : Option (GeneratorCoset (bridge π η)))
    (ha : answers a = (back π η) ⁻¹' S) : answers (backList π η dom a) = S := by
  rw [backList,retain_correct _ _ dom.faithful dom.covers,Dispatch.Result.shift_exact,ha]
  simp only [mul_one]
  exact Set.image_preimage_eq S (back_onto π η he)

def projectBridge {S : Set B} (a : Stack.Reply (back π η ⁻¹' S)) : Stack.Reply S where
  answer := backList π η dom a.answer
  sound := backList_exact π η dom he _ a.sound
  short := backList_short π η dom _

end Passive

end Mixed
end GI.LogSquared.Positions
end

