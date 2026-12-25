module

public import GITheory.LogSquared.Models.Selected

@[expose] public section

/-! # The first hyperbolic pair in a displayed orthogonal space -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Orthogonal GI.Height.OuterBudget.Quad
open GI.LogSquared.Classical.Polar GI.LogSquared.Models
open QuadraticMap Module

namespace PlaneScan
variable {F W : Type} [Field F] [DecidableEq F] [Finite F] [AddCommGroup W] [Module F W]
    [Finite W] (Q : QuadraticForm F W) (s : List W)


def test (a : W × W) : Bool :=
  decide (Q a.1 = 0 ∧ Q a.2 = 0 ∧ polar Q a.1 a.2 = 1)

def pick := ((s ×ˢ s).find? (test Q)).getD (0,0)

variable (hs : ∀ x, x ∈ s) (hq : Q.polarBilin.Nondegenerate) (hd : 3 ≤ finrank F W)

include hs hq hd in
theorem success :
    Q (pick Q s).1 = 0 ∧ Q (pick Q s).2 = 0 ∧ polar Q (pick Q s).1 (pick Q s).2 = 1 := by
  unfold pick
  cases he : (s ×ˢ s).find? (test Q) with
  | none =>
    obtain ⟨P⟩ := plane (Levi.radical hq) hd
    exact (List.find?_eq_none.mp he (P.u,P.v) (List.mem_product.mpr ⟨hs _,hs _⟩)
      (decide_eq_true (show Q P.u = 0 ∧ Q P.v = 0 ∧ polar Q P.u P.v = 1 from
        ⟨P.left,P.right,P.dual⟩))).elim
  | some a =>
    have ht := List.find?_some he
    exact of_decide_eq_true ht

def first (hs : ∀ x, x ∈ s) (hq : Q.polarBilin.Nondegenerate) (hd : 3 ≤ finrank F W) :
    Plane Q :=
  ⟨(pick Q s).1,(pick Q s).2,(success Q s hs hq hd).1,
    (success Q s hs hq hd).2.1,(success Q s hs hq hd).2.2⟩

end PlaneScan

end GI.LogSquared.Coordinates.Native
end
