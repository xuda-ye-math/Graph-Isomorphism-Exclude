module

public import GIReduce.Algebra.Finite.Cost.Bounds.Frame
public import GIReduce.Algebra.Finite.Cost.Rows.Inspect
public import GIReduce.Algebra.Finite.Cost.Rows.Saturate

@[expose] public section

/-!
# One materialized operator algebra and one inspection

The charged row programs give exactly the operator generators, followed
by either a common-kernel row list or the values of all primitive labels.
The bound depends polynomially on the local data capacities.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

open Module Transport RowProgram Solvable
open scoped IsMulCommutative

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] {N : Frame.{u,v} p P}
    {h : ℕ} {c : Capacity P}

def inspectLimit (p b g : ℕ) := algebraUnits (b^2) g + inspectUnits p b b (b^2+1) (b^2)

theorem inspect_bound {r t e m k : ℕ} (p b g : ℕ)
    (hr : r ≤ b) (ht : t ≤ b) (he : e ≤ b^2) (hm : m ≤ b^2+1) (hk : k ≤ g) :
    algebraUnits e k + inspectUnits p r t m e ≤ inspectLimit p b g := by
  unfold inspectLimit algebraUnits roundUnits inspectUnits projectionUnits basisUnits
    passUnits discardUnits equalUnits commonUnits
  gcongr

variable (N) (s : List N.G) (ha : N.action.Commuting (listGroup s))

def stageCost :=
  let _ := N.algebra_commutes ha
  let M := N.restrict s
  units (algebra M.action M.gens N.coords) +
    ((inspect N.coords (N.algebraData s)).requests pair).length

theorem stage_data :
    let _ := N.algebra_commutes ha
    let _ := N.finite_algebra (listGroup s)
    let d := N.algebraData s
    let _ := d.decEq
    let M := N.restrict s
    (algebra M.action M.gens N.coords).run service = d.gens ∧
    (inspect N.coords d).run pair =
      (if reducedTest d then Sum.inr (projections d) else Sum.inl (commonRows N.coords d)) := by
  intro ha' hf d he M
  exact ⟨algebra_run _ _ _ M.generated,(inspect_spec _ _).1⟩

theorem stage_bound (e : Fits c N h) (hs : s.length ≤ c.g) :
    stageCost N s ha ≤ inspectLimit p c.b c.g := by
  let _ := N.algebra_commutes ha
  let _ := N.finite_algebra (listGroup s)
  let d := N.algebraData s
  let _ := d.decEq
  let M := N.restrict s
  have h₁ := algebra_units M.action M.gens N.coords
  have h₂ := (inspect_spec N.coords d).2
  rw [(N.algebraData_lengths s).2] at h₂
  have hl : M.gens.length ≤ c.g := by simpa [M,Frame.restrict,asMembers] using hs
  exact (Nat.add_le_add h₁ h₂).trans
    (inspect_bound p c.b c.g ((le_max_left _ _).trans e.width)
      ((le_max_right _ _).trans e.width) e.pairCount
      ((N.algebraData_lengths s).1.trans (Nat.succ_le_succ e.pairCount)) hl)

end GI.FiniteAlgebra.Dispatch.Cost
