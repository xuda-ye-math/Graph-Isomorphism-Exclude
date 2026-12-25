module

public import GIReduce.LogSquared.Positions.TreePassivePieces

@[expose] public section

/-!
# A complete short answer by one comparison per coset of any kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {m : ℕ} (a : Basis (Fin m) F C) (x y : V)
    (K : Subgroup S) (rs : List S) (hr : Covers K rs)

variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq S] (D : Service.Domain S X)

include hr a in
def collect (r : Query.Saved (keep R x y K) id rs) : Stack.Reply (mixedSet R.action C x y) := by
  let _ := Finite.of_injective _ D.faithful
  let L := successful R x y K rs r
  have he := successful_eq R x y K rs hr r
  have hc : TernaryClosed (⋃ z ∈ L, z.solutions) :=
    he.symm ▸ Stack.closed R.action a R.commutes x y
  exact ⟨BudgetTest.shorten D.member (GeneratorCoset.mergeSuccesses L),
    (BudgetTest.shorten_exact _ D.member_iff _).trans
      ((GeneratorCoset.mergeSuccesses_correct L hc).trans he),
    BudgetTest.shorten_limit _ D.member_iff _⟩

include hr a in
def sweep : Query (branchReply R x y K) (Stack.Reply (mixedSet R.action C x y)) :=
  (Query.gather (keep R x y K) id rs).bind fun r => .done (collect R a x y K rs hr D r)

include hr a in
theorem sweep_trace (g : ∀ t, branchReply R x y K t) :
    (sweep R a x y K rs hr D).requests g = rs := by
  simp only [sweep,Query.requests_bind,Query.gather_requests,List.map_id,Query.requests,
    List.append_nil]

end Passive

end Mixed
end GI.LogSquared.Positions
end

