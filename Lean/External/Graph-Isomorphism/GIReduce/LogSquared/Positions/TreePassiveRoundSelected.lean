module

public import GIReduce.LogSquared.Positions.TreePassiveRoundPanel

@[expose] public section

/-!
# Construct the product projection on the selected socle coordinates
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree Subgroup
variable {p k b : ℕ} [Fact p.Prime] {Y Q I : Type} {z : Limits}
    (v : Instance p Y z) [Group Q] (q : v.q.H →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    [Fintype I] [DecidableEq I] (ι : I → Index P) (hi : Injective ι)
    [∀ i, DecidableEq (simpleType P (ι i))] {w : I → ℕ}
    (D : ∀ i, Paired (simpleType P (ι i)) p (w i))
    (h : ∀ i, (D i).KernelBound k)

variable (a : Limits) (cap : ∀ i, Nat.clog 2 (Nat.card (D i).position) ≤ a.a)
    (width : ∀ i, w i ≤ a.r) (count : Fintype.card I + 1 ≤ 2^a.r)

def selectedPrice : Projection v (pairedPanel D h a cap width count) (pairRate k) where
  group := layer q P
  T i := simpleType P (ι i)
  groups i := inferInstanceAs (Group (simpleType P (ι i)))
  finite i := inferInstanceAs (Finite (simpleType P (ι i)))
  simple i := inferInstanceAs (IsSimpleGroup (simpleType P (ι i)))
  perfect i := inferInstanceAs (Group.IsPerfect (simpleType P (ι i)))
  map := selectedAxes q P ι
  onto := selectedAxes_onto q hq P ι hi
  matrices i := by
    change finrank (D i).model.field (D i).space *
      (finrank (D i).model.field (D i).space * Nat.clog 2 (Nat.card (D i).model.field)) ≤ _
    rw [(D i).width]
    exact (D i).matrixBits k
  orders i := (D i).orderBits (h i)

end Passive

end Mixed
end GI.LogSquared.Positions
end

