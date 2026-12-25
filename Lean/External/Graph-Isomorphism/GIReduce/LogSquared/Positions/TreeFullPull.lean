module

public import GIReduce.LogSquared.Positions.TreeRowLift

@[expose] public section

/-!
# Restore the entire preimage of a computed coset including the projection kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {G H : Type} [Group G] [Group H] (π : G →* H) (τ : H → G)
    (k : List G) (hτ : Function.RightInverse τ π) (hk : listGroup k = π.ker)

def expand (a : Option (GeneratorCoset H)) : Option (GeneratorCoset G) :=
  a.map fun c => ⟨c.generators.map τ ++ k,τ c.rep⟩

include hτ hk in
theorem expand_group (s : List H) :
    listGroup (s.map τ ++ k) = (listGroup s).comap π := by
  have he : (listGroup (s.map τ)).map π = listGroup s := by
    rw [← listGroup_map,List.map_map,show π ∘ τ = id from funext hτ,List.map_id]
  rw [listGroup_append,hk,← Subgroup.comap_map_eq,he]

include hτ hk in
theorem expand_exact (a : Option (GeneratorCoset H)) :
    answers (expand τ k a) = π ⁻¹' answers a := by
  cases a with
  | none => rfl
  | some c =>
    change RightSet (listGroup (c.generators.map τ ++ k)) (τ c.rep) =
      π ⁻¹' RightSet (listGroup c.generators) c.rep
    rw [expand_group π τ k hτ hk,← lift_coset,hτ]

variable {P : Type} [Fintype P] [DecidableEq P] [DecidableEq G] (D : Service.Domain G P)

include hτ hk in
def preimageReply {S : Set H} (a : Stack.Reply S) : Stack.Reply (π ⁻¹' S) := by
  let _ := Finite.of_injective _ D.faithful
  refine ⟨BudgetTest.shorten D.member (expand τ k a.answer),?_,
    BudgetTest.shorten_limit _ D.member_iff _⟩
  rw [BudgetTest.shorten_exact _ D.member_iff,expand_exact π τ k hτ hk,a.sound]

end Batch

end Mixed
end GI.LogSquared.Positions
end

