module

public import Isomorphism.LogSquared.WideRAM.Frame

@[expose] public section

/-!
# Pricing all occurrences in a whole-frame transcript

The length of the local request includes its measure prefix. The
number of requests uses only the cover degree and the parameter,
as in the abstract second pass.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace WholeJob

variable (A : Family c w) (P : Projections c w) (f : Responses) (e : ℕ) (x : WholeJob)

def N := x.d + x.j.measure

theorem number : Paid N WholeJob.d (fun x => (x.deck A P f e).log.length) := by
  refine ⟨0,A.m,fun y => ?_⟩
  have count := ((A.price y.d y.hd).trace y.j y.compact (whole y.j) (whole_exact y.j)
    (y.responses P f e)).2.1
  simp only [deck,List.length_map,LogSquaredBudget.scale,pow_zero,one_mul]
  exact count.trans (Nat.pow_le_pow_left (by unfold N; have := y.j.degree_le_measure; omega) _)

theorem input : Paid N WholeJob.d (fun y => (y.deck A P f e).body.length) :=
  (Paid.input N WholeJob.d).mono fun y => (Nat.le_add_left _ 16).trans (Nat.le_add_left _ y.d)

def maximum (c : Rules) :=
  LogSquaredBudget (Exact.box c).param (Exact.box c).size x.N x.d

theorem local_le (z : x.Ask c w) : localSize z ≤ x.maximum c := by
  have t : localSize z ≤
      LogSquaredBudget (Exact.box c).param (Exact.box c).size x.j.measure x.d := by
    rw [LogSquaredBudget.scale]
    exact local_bound z
  exact t.trans (LogSquaredBudget.mono (Nat.le_add_left _ _) le_rfl)

theorem questions (v : Bits × Bits) (hv : v ∈ (x.deck A P f e).log) :
    v.1.length ≤ 2*x.maximum c+1 := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
  have h := ((x.site z).phase P f).body
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (x.local_le z)) _)

end WholeJob

end GI.LogSquared.Wide.Wire
end
