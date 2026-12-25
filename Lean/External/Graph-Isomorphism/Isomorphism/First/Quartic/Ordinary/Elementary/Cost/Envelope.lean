module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Cost.Trace

@[expose] public section

/-!
# Uniform input and reply allowances for the active routines

The only polynomial arguments are the credit of the root, the
fixed plan and the already compiled layer routine. In particular,
a child need not supply its own running-time estimate.
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open Regular Regular.ElementaryControl Regular.Comparison
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Regular.ElementaryControl.Cost

open GI.Quartic.Large.Linear
open Regular.Layers

def span (t : Raised.Plan) (p : GI.Bound.Monomial) :=
  Initial.power (p.substitute (OrbitSolver.domain t))

def width (t : Raised.Plan) (N : ℕ) :=
  span t Elementary.Available.extent N +
  span t (OrbitSolver.extent OrbitSolver.classifiedExponent) N

def response (n : ℕ) := 1 + (Payload.listBound n + Payload.permBound n)

def allowance (t : Raised.Plan) (N : ℕ) :=
  Initial.response t N + response (width t N)

def price (t : Raised.Plan) (layer : Routine) (N : ℕ) :=
  2+N+N+N+Initial.incoming t layer N+capacity t N+
    capacity t N*(2*allowance t N+1)+layer.fee N

theorem width_poly (t : Raised.Plan) : Poly (width t) :=
  (Initial.power_poly' _).add (Initial.power_poly' _)

theorem response_poly : Poly response := by
  have one := Poly.const 1
  have p : Poly Payload.permBound :=
    (Poly.input.add one).add (Poly.input.mul (Poly.input.add one))
  have s : Poly Payload.listBound :=
    ((power_poly 2).add one).add ((power_poly 2).mul p)
  exact one.add (s.add p)

theorem allowance_poly (t : Raised.Plan) : Poly (allowance t) :=
  (Initial.response_poly t).add (response_poly.comp (width_poly t))

theorem price_poly (t : Raised.Plan) (layer : Routine) : Poly (price t layer) := by
  have k := capacity_poly t
  have b := (((Poly.const 2).add Poly.input).add Poly.input).add Poly.input
  have p := (b.add (Initial.incoming_poly t layer)).add k
  have g := k.mul (((Poly.const 2).mul (allowance_poly t)).add (Poly.const 1))
  exact (p.add g).add (routine_poly layer)

theorem response_mono {m n : ℕ} (h : m ≤ n) : response m ≤ response n := by
  have p : Payload.permBound m ≤ Payload.permBound n :=
    Nat.add_le_add (Nat.succ_le_succ h) (Nat.mul_le_mul h (Nat.succ_le_succ h))
  have s := Nat.pow_le_pow_left h 2
  exact Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add (Nat.succ_le_succ s) (Nat.mul_le_mul s p)) p) 1

theorem response_le {G : Type} [Group G] {n N : ℕ} {t : Raised.Plan}
    (u : G →* Perm n) (b : Tables.Answer G) (short : Tables.Compact n b)
    (h : n ≤ width t N) : (Jobs.response u b).length ≤ allowance t N :=
  ((Jobs.response_length u b short).trans (response_mono h)).trans (Nat.le_add_left _ _)

theorem ordinal_le {N : ℕ} {t : Raised.Plan} : Initial.response t N ≤ allowance t N :=
  Nat.le_add_right _ _

end Regular.ElementaryControl.Cost

end GI.Quartic.OrdinaryRAM
