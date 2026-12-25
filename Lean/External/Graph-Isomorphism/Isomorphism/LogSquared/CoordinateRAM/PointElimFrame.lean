module

public import Isomorphism.LogSquared.CoordinateRAM.PointElimData

@[expose] public section

/-! # Bound both tables on the prime tape while traversing extension columns -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.FiniteAlgebra.ExtensionRows
namespace BlockRun
variable {p n : ℕ} [Fact p.Prime] {K V : Type} [Field K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Module (ZMod p) V]
    (ds : List (V →ₗ[ZMod p] ZMod p)) (c : Basis (Fin n) K V) (xs : List V)

def pair (ys : List V) :=
  First.Labels.pair (Elimination.rows ds xs) (Elimination.rows ds ys)

def initialTests (j : ℕ) := ((List.finRange n).take j).map c.coord

def state (j : ℕ) := pair ds (retained (initialTests c j) xs) (saved (initialTests c j) xs)

theorem state_zero : state ds c xs 0 = pair ds xs [] := by
  simp only [state,initialTests,List.take_zero,List.map_nil]
  rfl

theorem state_step (j : Fin n) :
    state ds c xs (j.val+1) =
      pair ds (projectRows (c.coord j) (retained (initialTests c j.val) xs))
        (saved (initialTests c j.val) xs ++ (pivot (retained (initialTests c j.val) xs) (c.coord j)).toList) := by
  have h : j.val < (List.finRange n).length := by simp
  have eq : (List.finRange n)[j.val] = j := by simp
  rw [state,initialTests,List.take_succ_eq_append_getElem h,eq,List.map_append,List.map_singleton,
    retained_snoc,saved_snoc]
  rfl

theorem state_bound (j : ℕ) : (state ds c xs j).length ≤
    2 * Elimination.capacity p xs.length ds.length + 1 + Elimination.capacity p n ds.length := by
  have a := Elimination.rows_length ds (retained (initialTests c j) xs)
  rw [retained_length] at a
  have hl : (saved (initialTests c j) xs).length ≤ n := by
    apply (saved_length _ _).trans
    simp [initialTests]
  have b := (Elimination.rows_length ds (saved (initialTests c j) xs)).trans
    (Nat.add_le_add (Nat.add_le_add_right hl _) (Nat.mul_le_mul_right _ hl))
  rw [state,pair,First.Labels.pair_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ a) _) b

theorem saved_last : saved (initialTests c n) xs = basisRows c xs := by
  rw [initialTests,List.take_of_length_le (by simp)]
  rfl

end BlockRun

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
