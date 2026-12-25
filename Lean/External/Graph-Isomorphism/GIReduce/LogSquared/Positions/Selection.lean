module

public import GIReduce.Position.Batches.Selection.Run
public import GITheory.Group.Services.Search.Domain

@[expose] public section

/-!
# One solvable subgroup for all quotients of a faithful permutation group

Use the given points as positions with trivial local groups. The generated
list does not depend on the quotient or the composition series.
-/

namespace GI.LogSquared.Positions
namespace Selection
open GI.Position GI.Position.Batches GI.Position.WreathAction
variable {G X : Type} [Group G] (D : GI.Service.Domain G X)

def plain : G →* Wreath Unit X where
  toFun g := ⟨1,D.ρ.toPerm g⟩
  map_one' := Wreath.ext rfl (map_one _)
  map_mul' _ _ := Wreath.ext (Subsingleton.elim _ _) (map_mul _ _ _)

theorem faithful : Function.Injective (plain D) :=
  fun _ _ h => D.faithful (congrArg Wreath.outer h)

def domain : GI.Position.Batches.Domain (plain D) (X × Unit) :=
  Domain.regularDomain (faithful D) D.points [()] D.covers (fun x => by simp)

theorem small (x : X) : Nat.card (localMap (plain D) x).range ≤ 2^1 :=
  (localMap (plain D) x).range.card_le_card_group.trans (by simp)

variable [DecidableEq G] [Fintype X] [DecidableEq X] (s : List G)

def pick := (domain D).solution (faithful D) D.points D.covers (small D) s

theorem uniform (hs : listGroup s = ⊤) :
    Group.IsSolvable (listGroup (pick D s)) ∧ (pick D s).length ≤ Fintype.card X^2 ∧
    ∀ K : Subgroup G, ∀ [K.Normal], ∀ c : CompositionChain (G ⧸ K),
      (K ⊔ listGroup (pick D s)).index ≤ c.beta := by
  have : Finite G := Finite.of_injective _ D.faithful
  have h := (domain D).solution_spec (faithful D) D.points D.covers (small D) (MonoidHom.id G) s hs
  refine ⟨h.1,?_,fun K _ c =>
    (domain D).all_quotients (faithful D) D.points D.covers (small D) s hs K c⟩
  simpa [pick,Nat.card_eq_fintype_card,pow_two] using h.2.1

end Selection
end GI.LogSquared.Positions

