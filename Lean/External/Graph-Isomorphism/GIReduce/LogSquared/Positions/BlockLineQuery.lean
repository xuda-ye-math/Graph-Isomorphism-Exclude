module

public import GIReduce.LogSquared.Positions.BlockOriginal
public import GIReduce.Table.Subset.Intersection

@[expose] public section

/-!
# No request in dimension zero and exactly one homogeneous request otherwise
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module GI.FiniteAlgebra
variable {A Z V G k : Type} [Ring A] [Group G] [Field k]
    [AddCommGroup Z] [Module A Z] [Module k Z]
    [AddCommGroup V] [Module A V] [Module k V] {p : Z →ₗ[A] V}

namespace Lifts
variable (D : Lifts k G p)

variable [Algebra k A] [IsScalarTower k A Z]

open GI.FiniteAlgebra.Transport
variable (s t : Split p) (l : List G) (hl : listGroup l = ⊤)
    (hn : 2^l.length ≤ Nat.card G) [FiniteDimensional k (V →ₗ[A] p.ker)]

theorem zero_task (hz : finrank k (V →ₗ[A] p.ker) = 0) :
    D.task s t = Set.univ := by
  have ha := finrank_zero_iff.mp hz
  apply Set.eq_univ_of_forall
  intro g
  rw [D.task_iff, ← D.translation]
  exact ha.elim _ _

abbrev Call (k : Type) [Field k] [Algebra k A] [Module k Z] [IsScalarTower k A Z]
    (p : Z →ₗ[A] V) := PLift (0 < finrank k (V →ₗ[A] p.ker))

def plan (hl : listGroup l = ⊤) (hn : 2^l.length ≤ Nat.card G) :
    Query (fun _ : Call k p => Stack.Reply (D.task s t)) (Stack.Reply (D.task s t)) :=
  if hz : finrank k (V →ₗ[A] p.ker) = 0 then
    .done ⟨GI.Tables.Subset.whole l, (GI.Tables.Subset.whole_correct hl).trans
      (D.zero_task s t hz).symm, by
        rintro c he
        cases he
        exact hn⟩
  else .ask ⟨Nat.pos_of_ne_zero hz⟩ Query.done

variable (service : Call k p → Stack.Reply (D.task s t))

theorem plan_cost :
    ((D.plan s t l hl hn).requests service).map (fun _ => finrank k ((V →ₗ[A] p.ker) × k)) =
      if finrank k (V →ₗ[A] p.ker) = 0 then [] else [finrank k (V →ₗ[A] p.ker)+1] := by
  unfold plan
  split
  · rfl
  · change [finrank k ((V →ₗ[A] p.ker) × k)] = _
    rw [finrank_prod, finrank_self]

end Lifts

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

