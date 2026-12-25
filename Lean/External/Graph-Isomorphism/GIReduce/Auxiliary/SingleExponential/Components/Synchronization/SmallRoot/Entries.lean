module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Generator
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.AlignedRow

@[expose] public section

/-!
# Computing the two diagonals of an aligned row

Make the right identity once in the original leaf coordinates. Pull it
to the common corner after applying the target correction if requested.
A child outside the row contributes a zero entry.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

open GI.Auxiliary.SingleExponential.Operators Ideals Subfields

namespace IdealRows

variable {F G I Z : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    {Y : Type} {τ : RightAction G Y} {center : Y → I}
    (L : Level M σ c τ center)
    (o : Y) (D : Leaves M σ c) [DecidableEq F] (b : ∀ i, IndexedBasis F (C i))

def raw (z : Z) := generator (b (c z)).2 (source D z)

def value (dest : Bool) (z : Z) : C (c z) :=
  if dest then (turn D z).symm (raw D b z) else raw D b z

open Classical in
def entry (dest : Bool) (r : G) (z : Z) : C (center o) :=
  if hz : z ∈ L.mem o then M.pull (place L o r z hz) (value D b dest (σ.act z r)) else 0

theorem entry_on (dest : Bool) (r : G) (z : Z) (hz : z ∈ L.mem o) :
    entry L o D b dest r z = M.pull (place L o r z hz) (value D b dest (σ.act z r)) := by
  rw [entry,dite_eq_left hz]

theorem entry_off (dest : Bool) (r : G) (z : Z) (hz : z ∉ L.mem o) :
    entry L o D b dest r z = 0 := by
  rw [entry,dite_eq_right hz]

variable [∀ i, IsSemisimpleRing (C i)]

theorem presents_source (r : G) (z : Z) :
    PresentsIdeal (row L o (source D) r z) (entry L o D b false r z) := by
  by_cases h : z ∈ L.mem o
  · rw [at_row _ _ _ _ _ h,entry_on _ _ _ _ _ _ _ h]
    exact transported_presents _ (presents _ _)
  rw [off_row _ _ _ _ _ h,entry_off _ _ _ _ _ _ _ h]
  exact PresentsIdeal.zero

theorem presents_target (t : G) (z : Z) :
    PresentsIdeal (row L o (target D) t z) (entry L o D b true t z) := by
  by_cases h : z ∈ L.mem o
  · rw [at_row _ _ _ _ _ h,entry_on _ _ _ _ _ _ _ h]
    exact transported_presents _ (transported_presents _ (presents _ _))
  rw [off_row _ _ _ _ _ h,entry_off _ _ _ _ _ _ _ h]
  exact PresentsIdeal.zero

end IdealRows

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
