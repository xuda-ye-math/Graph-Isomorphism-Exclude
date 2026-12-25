module

public import GIReduce.LogSquared.Positions.TreeCutColumns

@[expose] public section

/-!
# Two cyclic comparison families with a linear budget on the listed product
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {K I S : Type} [Group K] [Group S] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (f : K →* ((∀ i, T i) × S))

variable {p : ℕ} [Fact p.Prime] [Finite K] [DecidableEq K] [Group.IsSolvable S]
    {P : Type} [Fintype P] [DecidableEq P] (D : Domain K P)
    (l : List I) (hl : ∀ i, i ∈ l) (hp : IsPGroup p f.ker)

variable {F G V : Type} [Field F] [Finite F] [CharP F p] [Algebra (ZMod p) F]
    [FiniteDimensional (ZMod p) F] [Group G] [Finite G] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [DecidableEq F]
    (z : Supply F K) (u : Supply (ZMod p) K)
    (s : Splitter F) (j : G →* K) (hj : Function.Injective j)
open scoped GI.LogSquared.Positions.Mixed.Stack

def reduceColumns {W : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (ρ : ProjectiveRight F G V) (x y : W →ₗ[F] V) :
    Plan (slotReply F p f) (slotPrice F p f)
      (mixedSet (Stack.action W ρ) (End F W) x y)
      (finrank (ZMod p) F * finrank F (W →ₗ[F] V)) :=
  rename (widen (reduceOrdinary f D l hl hp z u s j hj (coverOf ρ) x.range y.range)
    (column_budget x _)) (column_labels ρ x y).symm

variable {C : Type} [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (A : Context F G V C) {m : ℕ} (b : Basis (Fin m) F C) (x y : V)
    (thin : finrank F (rowSpan F (cyclicRows b x)) ≤ 1)

def reduceThin :
    Plan (slotReply F p f) (slotPrice F p f) (mixedSet A.action C x y)
      (finrank (ZMod p) F * finrank F V) := by
  let X := rowSpan F (cyclicRows b x)
  let Y := rowSpan F (cyclicRows b y)
  have he : labels (coverOf A.action) X Y = mixedSet A.action C x y :=
    (mixedSet_eq A.action b A.commutes x y).symm
  have hc : charge (finrank (ZMod p) F) X ≤ finrank (ZMod p) F * finrank F V :=
    Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ thin).trans (one_mul _).le)
  exact rename (widen (reduceOrdinary f D l hl hp z u s j hj (coverOf A.action) X Y) hc) he

end Cut

end Mixed
end GI.LogSquared.Positions
end

