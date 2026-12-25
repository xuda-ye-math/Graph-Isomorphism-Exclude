module

public import GIReduce.Table.Fixed.Image

@[expose] public section

/-!
# Comparison with the ascending chief series

Turn a lifted chain into an ascending series by carrying the prefix
below its lower endpoint. The abelian products are identical. This
connects the structural estimates for mathematical chief series to the
data consumed by the fixed-series algorithm.
-/

namespace GI.Tables.Fixed.Chain

open GI.ChiefStep

variable {H : Type} [Group H] {s : ℕ} {B : Subgroup H}

def extend : {B : Subgroup H} → Chain H s B → ChiefSeries H B → ChiefSeries H ⊤
  | _, .top, c => c
  | _, @step _ _ _ _ _ _ _ A tail, c => extend tail (.step c A.chief)

theorem extend_prod (D : Chain H s B) (c : ChiefSeries H B) :
    (D.extend c).part true ⊤ = c.part true ⊤ * D.sizes.prod := by
  classical
  induction D with
  | top => rw [extend, sizes, List.prod_nil, Nat.mul_one]
  | @step K U _ _ A tail ih =>
    rw [extend, ih, sizes, ChiefSeries.part, top_inf_eq]
    by_cases h : IsMulCommutative (sectionGroup K U) <;> simp [h, Nat.mul_assoc]

theorem extend_length (D : Chain H s B) (c : ChiefSeries H B) :
    (D.extend c).levels.length = c.levels.length + D.depth := by
  induction D with
  | top => rfl
  | step A tail ih =>
    rw [extend, ih, depth, ChiefSeries.levels, List.length_append, List.length_singleton]
    omega

variable (D : Chain H s ⊥)

def ascending : ChiefSeries H ⊤ := D.extend .bot

theorem ascending_prod : D.ascending.part true ⊤ = D.sizes.prod := by
  rw [ascending, extend_prod, ChiefSeries.part, Nat.one_mul]

theorem ascending_length : D.ascending.levels.length = D.depth := by
  rw [ascending, extend_length, ChiefSeries.levels, List.length_nil, Nat.zero_add]

end GI.Tables.Fixed.Chain
