module

public import GITheory.Auxiliary.SingleExponential.Central.Copies
public import GITheory.Auxiliary.SingleExponential.Central.Width
public import GITheory.Auxiliary.SingleExponential.Central.Rule

@[expose] public section

/-!
# An exact semilinear encoding at a field-fixed refinement

The hypotheses on the refinement are independent of the reciprocal action.
The first two columns are the identity and the projection onto the given
orbit. Both are fixed by the argument action.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Operators Module Matrix
open scoped Kronecker

variable {F G I : Type} [Field F] [Group G]

namespace Prescription

variable {X J : Type} [Fintype X] [DecidableEq X] {π : G →* Equiv.Perm X}

namespace Expansion

variable {P : Prescription F G I} (E : P.Expansion π J)

open Encoding Coupling

abbrev Tests (X : Type) [Fintype X] [DecidableEq X] := Fin 4 ⊕ Central.Tests X

abbrev action (π : G →* Equiv.Perm X) : RightAction G (Tests X) := extra 4 (tests π)

abbrev SpaceOver (E : P.Expansion π J) (T : Type) := U E.R E.D E.B.D T E.B.L

abbrev enlarged (E : P.Expansion π J) (T : Type) := P.W × E.SpaceOver T

abbrev inclusion (E : P.Expansion π J) (T : Type) : P.W →ₗ[F] E.enlarged T :=
  LinearMap.inl F _ _

variable [Fintype J] [DecidableEq J] {T : Type} [Fintype T] [DecidableEq T]
    (C : Coupling E.R E.B.L E.B.D T) (hc : C.d = E.B.matrix)

def ops (a : E.B.L) : Tests X → End F (E.enlarged T) :=
  lower (C.columns E.D) a (arrow (Coupling.embed E.R E.B.L E.D E.B.D T) E.copies)

theorem identity (a : E.B.L) : E.ops C a (.inl 0) = 1 := rfl

theorem projection (a : E.B.L) :
    E.ops C a (.inl 1) = LinearMap.prodMap LinearMap.id 0 := rfl

include hc in
theorem encoding [Nonempty T] (a : E.B.L) (ha : Algebra.adjoin F ({a} : Set E.B.L) = ⊤) :
    Exact (action π) (E.ops C a) (E.inclusion T) P.Allowed := by
  have : Nonempty E.B.D := ⟨⟨0,P.hd E.B.i⟩⟩
  exact descend C.encoding (E.descent C hc) a ha

theorem unital [Fintype (Tests X)] (a : E.B.L) :
    (rule (action π) (E.ops C a)).Unital :=
  Encoding.unital _ _ (.inl 0) rfl (fun _ => rfl)

theorem tests_width (X : Type) [Fintype X] [DecidableEq X] :
    Nat.card (Tests X) ≤ 2 ^ (16006 * Fintype.card X) + Fintype.card X + 10 := by
  rw [Nat.card_sum,Nat.card_fin]
  have := Central.tests_width X
  omega

end Expansion

end Prescription
end GI.Auxiliary.SingleExponential.Central
