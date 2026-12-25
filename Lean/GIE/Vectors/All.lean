module

public import GIE.Vectors.Screen
public import GIE.Backend.Simultaneous

@[expose] public section

/-! # A separating family with exactly one slot per ambient dimension -/

noncomputable section
namespace GIE.Vectors.Query

open GI GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open scoped Classical

variable {l : ℕ} (main : GI.CFSG) (L : Backend.Leaves l Slots.exponent)
    (S : Backend.Tables l) (q : Query)

namespace Screen
variable {q} (r : q.Screen)

def step : q.Screen := if h : r.U ≠ ⊥ then r.next h else r

def cell : Option (GeneratorCoset q.N.G) :=
  if h : r.U ≠ ⊥ then ((r.request h).solve main L S).answer else some ⟨q.N.gens,1⟩

theorem step_iff (g : q.N.G) :
    delta q g ∈ r.step.U ↔ delta q g ∈ r.U ∧ g ∈ answers (r.cell main L S) := by
  rw [step,cell]
  split
  · rename_i h
    erw [dite_eq_left h,Fiber.exact]
    exact (r.remainder h _).trans (and_congr_right fun _ => (r.survives h g).symm)
  · erw [dite_eq_right ‹_›]
    exact (and_iff_left (show g ∈ RightSet (listGroup q.N.gens) 1 from by
      rw [mem_rightSet,q.N.generated]; exact Subgroup.mem_top _)).symm

theorem decreases : r.step.level + 1 ≤ r.level ∨ r.step.U = ⊥ := by
  rw [step]
  split
  · exact Or.inl (r.drops _)
  · exact Or.inr (not_not.mp ‹_›)

theorem zero : r.level = 0 ↔ r.U = ⊥ := by
  exact Submodule.finrank_eq_zero

end Screen

def atStep (i : ℕ) := Screen.step^[i] q.initial

theorem at_step (j : ℕ) : q.atStep (j+1) = (q.atStep j).step :=
  Function.iterate_succ_apply' _ _ _

theorem level (i : ℕ) : (q.atStep i).level ≤ q.N.dimension - i := by
  induction i with
  | zero =>
    change Module.finrank (ZMod q.p) (rowSpan (ZMod q.p) q.N.coords.gens) ≤ _
    rw [q.N.coords.spans,finrank_top,q.N.dimension_eq,Nat.sub_zero]
  | succ i ih =>
    rw [q.at_step]
    rcases (q.atStep i).decreases with he|he
    · omega
    rw [(Screen.zero _).mpr he]; omega

theorem invariant (g : q.N.G) (j : ℕ) :
    Screen.delta q g ∈ (q.atStep j).U ↔
      ∀ i < j, g ∈ answers ((q.atStep i).cell main L S) := by
  induction j with
  | zero =>
    change _ ∈ rowSpan (ZMod q.p) q.N.coords.gens ↔ _
    simp [q.N.coords.spans]
  | succ j ih =>
    rw [q.at_step,Screen.step_iff,ih,Nat.forall_lt_succ_right]

def component (i : Fin q.N.dimension) := (q.atStep i.val).cell main L S

theorem tests :
    (Cells.diagonal (q.component main L S)).solutions = q.solutions := by
  rw [Cells.diagonal_exact]
  have he := q.level q.N.dimension
  rw [Nat.sub_self,nonpos_iff_eq_zero,Screen.zero] at he
  ext g
  change (∀ i : Fin q.N.dimension, g ∈ answers ((q.atStep i.val).cell main L S)) ↔
    q.N.action.act g q.source = q.target
  rw [Fin.forall_iff,← q.invariant main L S,he]
  exact sub_eq_zero

def solve : Fiber q.solutions (q.s*q.s) :=
  (S.meet q.group (q.component main L S)).ofEq (q.tests main L S)

end GIE.Vectors.Query
