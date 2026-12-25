module

public import Isomorphism.LogSquared.CoordinateRAM.PointTowerScalar
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Span.Cyclic
public import GIMachine.Quartic.Affine.Twisted.Power

@[expose] public section

/-! # Keep the actual extension-field pivot before normalizing the projected rows -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.FiniteAlgebra.ExtensionRows
namespace BlockRun
variable {K V : Type} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    (cs : List (V →ₗ[K] K)) (xs : List V)

def tests : List (V → K) := cs.map fun c : V →ₗ[K] K => ⇑c

def pivot (c : V →ₗ[K] K) := xs.find? fun x => decide (c x ≠ 0)

def retained := kernelRows xs (tests cs)

def saved := FiniteAlgebra.echelon xs cs

theorem retained_length : (retained cs xs).length = xs.length := kernelRows_length _ _

theorem saved_length : (saved cs xs).length ≤ cs.length := echelon_length _ _

theorem retained_snoc (c : V →ₗ[K] K) :
    retained (cs ++ [c]) xs = projectRows c (retained cs xs) := by
  induction cs generalizing xs with
  | nil => rfl
  | cons b cs ih =>
    change retained (cs ++ [c]) (projectRows b xs) = _
    exact ih (projectRows b xs)

theorem saved_snoc (c : V →ₗ[K] K) :
    saved (cs ++ [c]) xs = saved cs xs ++ (pivot (retained cs xs) c).toList := by
  induction cs generalizing xs with
  | nil =>
    change FiniteAlgebra.echelon xs [c] = [] ++ (pivot xs c).toList
    rw [FiniteAlgebra.echelon, List.nil_append,pivot]
    cases xs.find? (fun x => decide (c x ≠ 0)) <;> rfl
  | cons b cs ih =>
    change FiniteAlgebra.echelon xs (b :: (cs ++ [c])) =
      FiniteAlgebra.echelon xs (b :: cs) ++ (pivot (retained cs (projectRows b xs)) c).toList
    conv => lhs; rw [FiniteAlgebra.echelon]
    conv => rhs; rw [FiniteAlgebra.echelon]
    cases xs.find? (fun x => decide (b x ≠ 0)) with
    | none => exact ih (projectRows b xs)
    | some y => exact congrArg (List.cons y) (ih (projectRows b xs))


end BlockRun

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
