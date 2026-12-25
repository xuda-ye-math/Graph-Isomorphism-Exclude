module

public import GIReduce.Algebra.Finite.Cost.Rows.Lift
public import GIReduce.Algebra.Finite.Subspace.Residual

@[expose] public section

/-!
# Total row-operation requests to prepare the affine residual

The two lifts, lower intersection and window use different row spaces.
Add their actual request counts. This includes the work of every
composed constraint as well as the pivot scans.
-/

namespace GI.FiniteAlgebra.RowProgram

open Module Dispatch Transport

variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (a : Coordinates K V) (rs ts us : List V)

def joinRows :=
  let L := (intersection a rs us).run service
  ((windows a (rs ++ us) L).run pair,(makeLift a rs us).run pair,(makeLift a ts us).run pair)

def joinCost :=
  let L := (intersection a rs us).run service
  units (intersection a rs us) +
    ((windows a (rs ++ us) L).requests pair).length +
    ((makeLift a rs us).requests pair).length +
    ((makeLift a ts us).requests pair).length

def joinUnits (g t r s u : ℕ) :=
  intersectionUnits r u t + windowUnits g (r+u) r t + liftUnits g r u t + liftUnits g s u t

theorem joinRows_spec :
    joinRows a rs ts us =
      (windowRows a (rs ++ us) (RowSpace.intersect a rs us),lift a rs us,lift a ts us) ∧
    joinCost a rs ts us ≤ joinUnits a.gens.length a.tests.length rs.length ts.length us.length := by
  obtain ⟨he,hu⟩ := intersection_spec a rs us
  obtain ⟨hw,hb⟩ := windows_spec a (rs ++ us) (RowSpace.intersect a rs us)
  obtain ⟨hr,h₁⟩ := makeLift_spec a rs us
  obtain ⟨ht,h₂⟩ := makeLift_spec a ts us
  rw [List.length_append,RowSpace.intersect_length] at hb
  simp only [joinRows,joinCost,he,hw,hr,ht,true_and]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hu hb) h₁) h₂

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] {N : Frame p P}
    (x : Rows N) (C : N.Cut)

theorem residual_data :
    joinRows N.coords x.rs x.ts C.rows =
      (x.constraints C,lift N.coords x.rs C.rows,lift N.coords x.ts C.rows) ∧
    joinCost N.coords x.rs x.ts C.rows ≤
      joinUnits N.coords.gens.length N.coords.tests.length
        x.rs.length x.ts.length C.rows.length :=
  joinRows_spec _ _ _ _

end GI.FiniteAlgebra.RowProgram
