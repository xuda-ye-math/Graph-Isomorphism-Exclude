module

public import GIReduce.LogSquared.Positions.TreeDualImageEntry

@[expose] public section

/-!
# Return the caller's value and round the square bound up to the level envelope
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open GI.LogSquared.Models Function Module
variable {p r W u m : ℕ} [Fact p.Prime] {α β Z : Type}
    (l : Level p r W u Z α m)

theorem Inherited.raise {I O P : Type} [Group P] {T : I → Type} [∀ i, Group (T i)]
    {b : ∀ i, Piece (T i) p r} {j : Cyclic (ZMod p) (nextGroup b P) m α}
    [Fintype I] [Fintype O] {B : O → PassiveFactor p r}
    {u₁ : ℕ} (h : Inherited b j W u B) (hu : u ≤ u₁) :
    Inherited b j W u₁ B :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.trans hu,h.2.2.2.2.1,
    h.2.2.2.2.2.1.trans (Nat.mul_le_mul_left _ hu),h.2.2.2.2.2.2⟩

def Level.returnAs (back : α → β) {u₁ : ℕ} (hu : u ≤ u₁) :
    Level p r W u₁ Z β m where
  O := l.O
  B := l.B
  P := l.P
  data := l.data
  I := l.I
  T := l.T
  pieces := l.pieces
  round := {
    index := l.round.index
    answer := l.round.answer
    dim := l.round.dim
    positive := l.round.positive
    task := l.round.task
    program := l.round.program.bind fun a => .done (back a)
    bound := by
      intro reply
      rw [Query.requests_bind,Query.requests,List.append_nil]
      exact l.round.bound reply }
  valid i := (l.valid i).raise hu

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

