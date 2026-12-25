module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Chart
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.System

@[expose] public section

/-!
# Label count, total dimension and ordered comparisons

A family over the working field has the same cardinal bounds as
over the ground field. The bound uses the original slot dimensions
before taking fourth powers. It therefore also covers line bases
that exist only on those fourth powers.
-/

noncomputable section

namespace GI.Vector.Coordinates

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame
open scoped TensorProduct

variable {F U G : Type} [Field F] [AddCommGroup U] [Module F U] [Group G]
    {ρ : LinearRight F G U}

namespace Family

variable (A : Family ρ) {m : ℕ}

theorem ordered (hk : Fintype.card A.I ≤ m^132) :
    Fintype.card (A.I × A.I) ≤ m^264 := by
  rw [Fintype.card_prod,show 264 = 132 + 132 from rfl,pow_add]
  exact Nat.mul_le_mul hk hk

theorem total [Module.Finite F U] (hk : Fintype.card A.I ≤ m^132)
    (hu : finrank F U ≤ m^4) :
    ∑ i, finrank F (A.W i) ≤ m^136 := by
  calc
    _ ≤ ∑ _ : A.I, m^4 := Finset.sum_le_sum fun i _ => (A.dimension i).trans hu
    _ = Fintype.card A.I * m^4 := by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    _ ≤ m^136 := by
      rw [show 136 = 132 + 4 from rfl,pow_add]
      exact Nat.mul_le_mul_right _ hk

end Family

namespace Decomposition

variable (D : Decomposition ρ) (S : D.fourth.Scheme)

def Small : Prop :=
  ∀ x, Fintype.card (S.pieces x).I ≤ finrank F (D.fourth.V x)^33

theorem power_count (h : D.Small S) :
    @Fintype.card S.family.I S.family.finite ≤ finrank F U ^ 132 := by
  have he := S.count 33 h
  rw [FourthPower.dimension,← pow_mul] at he
  exact he

theorem system_small (T : D.System)
    (hr : ∀ x, Fintype.card (T.pieces x).I ≤ finrank F (D.V x) ^ 33) :
    D.Small T.four := by
  exact fun x : D.X => (T.pieces x).four_size 33 (hr x)

end Decomposition

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Affine.Frame.{0,0} p P d} {E : Type} [Field E] [Algebra N.powerBase.K E]
    (D : Decomposition (FourthPower.change E N.powerBase.representation))
    (S : D.fourth.Scheme)

abbrev assembled : Family (N.actionOver E) := S.family

theorem assembled_count (h : D.Small S) :
    Fintype.card (assembled D S).I ≤ N.dimension^132 := by
  have hw := D.power_count S h
  rw [finrank_baseChange] at hw
  exact hw.trans (Nat.pow_le_pow_left N.powerBase.dim_le _)

theorem assembled_bounds (h : D.Small S) :
    let A := assembled D S
    Fintype.card A.I ≤ N.dimension^132 ∧
      (∑ i, finrank E (A.W i)) ≤ N.dimension^136 ∧
      Fintype.card (A.I × A.I) ≤ N.dimension^264 := by
  have hk := assembled_count D S h
  refine ⟨hk,(assembled D S).total hk ?_,(assembled D S).ordered hk⟩
  rw [FourthPower.extended_dimension]
  exact Nat.pow_le_pow_left N.powerBase.dim_le _

end GI.Vector.Coordinates
