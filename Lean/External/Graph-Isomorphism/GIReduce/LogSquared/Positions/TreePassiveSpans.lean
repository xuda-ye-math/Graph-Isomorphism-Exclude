module

public import GIReduce.LogSquared.Positions.TreePassiveTransversal

@[expose] public section

/-!
# Compute both cyclic orbit spans and preliminary units from their lists
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I X Y : Type} [Group S] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (ρ : RightAction S Y) (f : ∀ i, S →* T i)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

open GI.Service
variable [DecidableEq S] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (D : Service.Domain S X) (s : List S) (hs : listGroup s = ⊤)

variable [Fintype I] [DecidableEq I] (B : Finset I)

variable (h : Labels A ρ.toPerm f)
    {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F]

open GI.LogSquared.Coordinates Discrepancy
variable (u : I → ℕ) (hu : ∀ i, Nat.card (T i) ≤ 2^u i)
variable (x y : V)

def preliminaryRows := R.spanRows b (gens A ρ f D s hs B h R b u) x

include hs hu in
theorem preliminaryRows_spec :
    let l := preliminaryRows A ρ f D s hs B h R b u x
    l.length ≤ n ∧ LinearIndependent F l.get ∧
      rowSpan F l = R.orbitSpan (corrected A ρ.toPerm f h B R) x :=
  R.spanRows_correct b _ x (output A ρ f D s hs B h R b u hu).1.generated

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)

def preliminaryUnit (g : S) :=
  R.correction field a b (preliminaryRows A ρ f D s hs B h R b u x)
    (preliminaryRows A ρ f D s hs B h R b u y) g

include hs hu in
theorem preliminaryUnit_iff (g : S) :
    (preliminaryUnit A ρ f D s hs B h R b u x y field a g).isSome ↔
      R.aligns (R.orbitSpan (corrected A ρ.toPerm f h B R) x)
        (R.orbitSpan (corrected A ρ.toPerm f h B R) y) g := by
  rw [preliminaryUnit,Context.correction_iff,
    (preliminaryRows_spec A ρ f D s hs B h R b u hu x).2.2,
    (preliminaryRows_spec A ρ f D s hs B h R b u hu y).2.2]


end Passive

end Mixed
end GI.LogSquared.Positions
end

