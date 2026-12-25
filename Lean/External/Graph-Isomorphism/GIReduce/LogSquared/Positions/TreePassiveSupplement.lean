module

public import GIReduce.LogSquared.Positions.TreePassiveSteps

@[expose] public section

/-!
# Generate the supplement in at most the square of the domain degree many rounds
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

variable (R : Routine K pick) (s : List G)

def output :=
  let d := Fintype.card X
  D.reduce (descendList D K pick R d (d^2) (D.reduce s))

theorem output_length : (output D K pick R s).length ≤ Fintype.card X ^ 2 :=
  D.reduce_bound _

variable [DecidableEq (Subgroup G)] (hs : listGroup s = ⊤)

include hs in
theorem output_eq :
    listGroup (output D K pick R s) =
      run K pick (Fintype.card X) (2^(Fintype.card X^2)) := by
  simp only [output,Domain.reduce_eq,descendList_eq,hs,run,Nat.log_pow (by decide : 1 < 2)]

include hs in
def seeds : Seeds (run K pick (Fintype.card X) (2^(Fintype.card X^2))) where
  entries := fullList _ _ (output_eq D K pick R s hs)
  top := fullList_eq _ _ _
  short := by
    let _ := Finite.of_injective _ D.faithful
    rw [fullList,liftList_length,← output_eq D K pick R s hs]
    exact compressWith_order D.member_iff _

end Normalizers

end Passive

end Mixed
end GI.LogSquared.Positions
end

