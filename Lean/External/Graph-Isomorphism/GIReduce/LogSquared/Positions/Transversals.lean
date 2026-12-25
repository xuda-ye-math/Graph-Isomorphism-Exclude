module

public import GIReduce.LogSquared.Positions.CoreList
public import GIReduce.LogSquared.Coordinates.RightCosets

@[expose] public section

/-!
# Computing a full right transversal and generators for each row
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

open GI.Service
namespace Named
variable {G X I : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
    (A : Named G I) [∀ i, Fintype (A.V i)] [∀ i, DecidableEq (A.V i)]
    [∀ i, Fintype (A.covectors i)] [∀ i, DecidableEq (A.covectors i)]
    (D : Domain G X)
variable (s : List G) (hs : listGroup s = ⊤)

open GI.Position.Batches GI.LogSquared.Coordinates

def rowMember (x : A.Frame) := D.member (A.rowList D x s)

include hs in
theorem rowMember_iff (x : A.Frame) (g : G) : A.rowMember D s x g ↔ g ∈ A.row x := by
  rw [rowMember,D.member_iff,A.rowList_eq,hs,top_inf_eq]

def transversal (r m : ℕ) (x : A.Frame) :=
  tails (A.row x) (A.rowMember D s x) (A.rowMember_iff D s hs x) s (2^(r*(4*r+m)))

variable [∀ i, Finite (A.E i)] {r : ℕ} (hw : ∀ i, A.width i ≤ r)

include hw in
theorem transverse {m : ℕ} (x : A.Frame) (hx : A.allowed r m x) :
    RightCosets.Output (A.row x) (A.transversal D s hs r m x) (A.rowList D x s) ∧
    (A.transversal D s hs r m x).length = (A.row x).index := by
  have : Finite G := Finite.of_injective _ D.faithful
  have hi := (A.row_index hw x).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left r (A.allowed_length hx)))
  have h := RightCosets.output (A.row x) (A.rowMember D s x)
    (A.rowMember_iff D s hs x) s _ hs hi
  exact ⟨⟨h.covers,h.distinct,by rw [A.rowList_eq,hs,top_inf_eq]⟩,
    RightCosets.count _ h.distinct h.covers⟩

end Named

end GI.LogSquared.Positions
end

