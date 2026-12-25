module

public import GIReduce.LogSquared.Positions.TreeDualImageComponents
public import GIReduce.LogSquared.Positions.TreeCutCornerCyclic

@[expose] public section

/-!
# Compare each nonempty grade inside the subgroup returned by the preceding one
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
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
open GI.LogSquared.Classical.Natural
variable {K L B : Type} [Group K] [Group L] [Group B] (f : K →* L)
    (δ : K →* B) {p M : ℕ} [Fact p.Prime] (lay : ImageLayer f δ p M)
    {Q : Type} {R : Q → Type} {fee : Q → ℕ}
    {P : Type} [Fintype P] [DecidableEq P] [DecidableEq K] (D : Domain K P)
    [Finite K] (send : Packets p f R fee) (leaf : Cut.AffineBase (ZMod p) K R fee)
    {G : Type} [Group G] [Finite G] (j : G →* K) (hj : Function.Injective j)
open Cut
open GI.LogSquared.Positions.Mixed.Blocks Blocks.Sections
variable {A F Z : Type} [Ring A] [Field F] [Finite F] [Algebra (ZMod p) F] [Algebra F A]
    [AddCommGroup Z] [Module A Z] [Module F Z] [IsScalarTower F A Z]
    [FiniteDimensional F Z]
    (U : Blocks.Sections.Cover A F G Z) (x y : Z) (b : Cut.Graded U x y p)
include lay hj

def onTicket (t : U.Ticket x y) :
    Cut.Plan R fee (U.solutionsAt x y (t.depth+1))
      (M^3 * finrank (ZMod p) F * gradeDim A Z F t.depth) := by
  let H := Tail.group t.coset
  let a := compareImages f δ lay D send leaf (j.comp H.subtype)
    (hj.comp H.subtype_injective) (b t).blocks (b t).order
  have hc := (Cut.grade_price (b t)).trans (Nat.mul_le_mul_left _ t.input_width.le)
  rw [Nat.mul_assoc]
  exact Cut.finish (Cut.rename (Cut.widen a (Nat.mul_le_mul_left (M^3) hc))
    (b t).exactSet) t.lift

def afterTicket {n : ℕ} (hn : n < finrank F A) (a : Stack.Reply (U.solutionsAt x y n)) :
    Cut.Plan R fee (U.solutionsAt x y (n+1))
      (M^3 * finrank (ZMod p) F * gradeDim A Z F n) := by
  cases he : a.answer with
  | none => exact ⟨.done ⟨none,U.no_next x y a he,fun _ h => by contradiction⟩,
      fun _ => Nat.zero_le _⟩
  | some c => exact onTicket f δ lay D send leaf j hj U x y b (U.ticket x y hn a c he)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

