module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Installed

@[expose] public section

/-!
# Paying for a chart packet before choosing the degree

The original installation and all degree-specific installations agree
on the two projections used to price a chart. These equalities precede
the choice of a branch or a particular invocation.
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM.Formula GI.Quartic.OrdinaryRAM GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan seed)
open GI.Quartic.Model.Installed (localPlan)
open GI.Quartic.Model.Reduced.Installed (base)

theorem chartPower_eq (u v : Frame.Raised.Plan) (k l : ℕ) :
    chartPower (plan u k) = chartPower (plan v l) := by
  simp only [chartPower, principalLimit, orbitLimit, OrbitSolver.domain, plan, Frame.Enumeration.ready,
    Frame.Enumeration.Coverage.plan, Frame.Enumeration.Coverage.install, Frame.Enumeration.Coverage.prepare,
    Frame.Mixed.prepare, Frame.Enumeration.Coverage.width, seed]

theorem uniform_bound {f : ℕ → ℕ} (hf : Poly f) :
    ∃ A b : ℕ, ∀ (d n : ℕ) (q : Query), 2 ≤ n →
      Fits q ((n ^ chartPower (plan (localPlan base 0 0 d) 0))^8) →
      f q.word.length ≤ A * n^b := by
  obtain ⟨C,k,hf⟩ := hf
  obtain ⟨A,b,h⟩ := Fits.packet_poly.add (Poly.const 1)
  refine ⟨C*A^k,((chartPower (plan base 0) * 8 + 1) * b)*k,?_⟩
  intro d n q hn fit
  rw [chartPower_eq _ base _ 0] at fit
  let s := (n ^ chartPower (plan base 0))^8
  have hs : 0 < s := pow_pos (pow_pos (by omega) _) _
  have le : s+1 ≤ s*n := by
    have := Nat.mul_le_mul_left s hn
    omega
  have hw := (Nat.add_le_add_right fit.length 1).trans (h s)
  apply (hf _).trans
  rw [Nat.pow_mul, Nat.mul_assoc, ← Nat.mul_pow, Nat.pow_mul, Nat.pow_succ, Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))) _)

end GI.Quartic.Large.Linear.Jobs.ChartRAM

