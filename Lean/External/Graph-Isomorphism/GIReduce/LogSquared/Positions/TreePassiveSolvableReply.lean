module

public import GIReduce.LogSquared.Positions.TreePassiveSolvableLeaf

@[expose] public section

/-!
# Evaluate and compress the solvable service without a transporter oracle
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Service
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y]
    {E : Envelope Y} {d : ℕ} {α : Type} (q : Cyclic (ZMod p) E.image d α)
    {e n m : ℕ} (f : Basis (Fin e) (ZMod p) q.F)
    (b : Basis (Fin n) q.F q.V) (a : Basis (Fin m) q.F q.C)

variable [Group.IsSolvable E.image]

variable [DecidableEq Y]

def Cyclic.solvableLeaf : Stack.Reply (mixedSet q.task.action q.C q.x q.y) := by
  letI : DecidableEq q.H := q.injective.decidableEq
  let _ : Finite q.H := Finite.of_injective _ q.injective
  let L := q.letters
  let r := (q.linearLeaf b a).fromFieldBasis f
  refine ⟨retain L.ρ L.points r.answer,?_,?_⟩
  · rw [retain_correct L.ρ L.points L.faithful L.covers,r.correct,q.linearLeaf_exact]
  · intro c hc
    obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp hc
    exact (compressWith_order (GI.Sift.fastMember_correct L.ρ L.faithful L.points L.covers)
      w.generators).trans (Subgroup.card_le_card_group _)

def solvableTerminal (p : ℕ) [Fact p.Prime] (E : Envelope Y) [Group.IsSolvable E.image] :
    TerminalSolver p E :=
  fun {_ _} q _ _ {_ _ _} f b a => q.solvableLeaf f b a

end Passive

end Mixed
end GI.LogSquared.Positions
end

