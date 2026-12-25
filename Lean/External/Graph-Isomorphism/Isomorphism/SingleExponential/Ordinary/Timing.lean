module

public import GITheory.Bound.SingleExponential.Scale
public import GITheory.FPT.Estimates
public import GIReduce.Vector.Affine.SingleExponential.Policy
public import Isomorphism.SingleExponential.Auxiliary.Access
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# The physical allowance of a frame invocation

The choice of local algorithm is fixed before the input and the
transcript. The degree is the sole input used to produce its unary
allowance. In chart mode the same physical span solver and the same
automorphism estimate select every nonprincipal cell.

The mixed controller also uses the short request scale. Bounding it
separately avoids requiring a factorial allowance for a short request.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.RAM.Formula GI.RAM.Auxiliary.SingleExponential
open GI.Vector.Affine.Job.Seed

inductive Method where
  | direct
  | chart (main : GI.CFSG.Factors) (aux : Solver) (valid : Physical aux)

namespace Method

def exponent : Method → ℕ → ℕ
  | .direct => GI.Enumeration.degreeExponent
  | .chart _ _ _ => id

def work (m : Method) (d : ℕ) := 2 ^ m.exponent d

@[instance_reducible] def policy (d : ℕ) : Method → Policy d
  | .direct => Policy.direct d
  | .chart main aux _ => (⟨_,main.aut,aux⟩ : Charts d).policy

theorem exponent_visible {α : Type} {Γ : Context α} {d : α → ℕ}
    (m : Method) (hd : Num Γ d) : Num Γ (fun i => m.exponent (d i)) := by
  cases m with
  | direct => exact hd.mul (First.Cap.log_num (hd.add (Num.const _ 2)))
  | chart => exact hd

theorem lower {d : ℕ} (m : Method) (hd : 5 ≤ d) : (Scales.mk d).W ≤ m.work d := by
  cases m with
  | direct => exact (Scales.mk d).W_le_F.trans (GI.Enumeration.old_work_le hd)
  | chart => exact le_rfl

end Method

class Timing (allowance : outParam (ℕ → ℕ)) where
  method : Method
  paid : ∀ d, method.work d ≤ allowance d

namespace Timing

@[instance_reducible] def direct : Timing GI.Enumeration.workScale where
  method := .direct
  paid _ := le_rfl

@[instance_reducible] def chart (main : GI.CFSG.Factors) (aux : Solver)
    (valid : Physical aux) : Timing GI.SingleExponential.workScale where
  method := .chart main aux valid
  paid _ := le_rfl

variable {allowance : ℕ → ℕ} [T : Timing allowance]

abbrev work := T.method.work

abbrev exponent := T.method.exponent

scoped instance policy (d : ℕ) : Policy d := T.method.policy d

theorem power (d : ℕ) : work d = 2 ^ exponent d := rfl

theorem lower {d : ℕ} (hd : 5 ≤ d) : (Scales.mk d).W ≤ work d :=
  T.method.lower hd

theorem degree {d : ℕ} (hd : 5 ≤ d) : d + 2 ≤ work d :=
  (GI.SingleExponential.degree_le_work hd).trans (lower hd)

theorem exponent_visible {α : Type} {Γ : Context α} {d : α → ℕ}
    (hd : Num Γ d) : Num Γ (fun i => exponent (d i)) :=
  T.method.exponent_visible hd

theorem short_visible {α : Type} {Γ : Context α} {d : α → ℕ}
    (hd : Num Γ d) (large : ∀ i, 5 ≤ d i) (hw : Num Γ (fun i => work (d i))) :
    Num Γ (fun i => (Scales.mk (d i)).W) :=
  (First.Cap.capped hw hd).congr fun i => min_eq_right (lower (large i))

theorem request_visible {α : Type} {Γ : Context α} {d : α → ℕ}
    (hd : Num Γ d) (large : ∀ i, 5 ≤ d i) (hw : Num Γ (fun i => work (d i))) :
    Num Γ (fun i => (Scales.mk (d i)).P) := by
  have bound := First.Cap.fixed_power (short_visible hd large hw) 64
  exact (First.Cap.capped bound (First.Cap.square hd)).congr fun i =>
    min_eq_right (GI.SingleExponential.request_le_work_pow ((by decide : 2 ≤ 5).trans (large i)))

end Timing

namespace DirectTiming

scoped instance : Timing GI.Enumeration.workScale := Timing.direct

end DirectTiming

end GI.Quartic.OrdinaryRAM
