module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Visible.Socle

@[expose] public section

/-!
# Returning the faithful lifts in the recursive order
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.FiniteAlgebra.Transport GI.Tables GI.Service

open GI.Vector.Homogeneous.Split.Atoms GI.RadicalFree Subgroup

namespace Socle

namespace Cursor

variable {p : Problem} (c : Cursor p)

def output := (collect p.v.D p.π p.onto p.s p.full p.t p.ker p.free p.bounded
  c.fuel c.l c.normal c.contains c.small).gens

theorem short_output : c.output.length ≤ Fintype.card p.v.X ^ 2 :=
  (collect p.v.D p.π p.onto p.s p.full p.t p.ker p.free p.bounded
    c.fuel c.l c.normal c.contains c.small).short

theorem empty (h : c.closed) : c.output = [] := by
  have hs : ∀ a : Nat.card (listGroup c.l) < 2 ^ (c.fuel - 1 + 1),
      (collect p.v.D p.π p.onto p.s p.full p.t p.ker p.free p.bounded
        (c.fuel - 1 + 1) c.l c.normal c.contains a).gens = [] := by
    intro a
    rw [collect]
    split
    · rfl
    · next he => exact False.elim (Option.some_ne_none _ (he.symm.trans h))
  rw [Nat.sub_add_cancel c.pos] at hs
  exact hs c.small

theorem return_step (h : ¬ c.closed) : c.output = p.v.D.reduce
    (p.v.D.normal p.s [c.seed h] ++ c.step.output) := by
  have hs : ∀ a : Nat.card (listGroup c.l) < 2 ^ (c.fuel - 1 + 1),
      (collect p.v.D p.π p.onto p.s p.full p.t p.ker p.free p.bounded
        (c.fuel - 1 + 1) c.l c.normal c.contains a).gens = p.v.D.reduce
          (p.v.D.normal p.s [c.seed h] ++ (c.child h).output) := by
    intro a
    rw [collect]
    split
    · next he => exact False.elim (h he)
    next q he =>
      have ee : q = c.outside.get (Option.ne_none_iff_isSome.mp h) :=
        Option.some.inj (he.symm.trans (Option.some_get _).symm)
      subst q
      rfl
  rw [Nat.sub_add_cancel c.pos] at hs
  simp only [step,dite_eq_right h]
  exact hs c.small

end Cursor

namespace Problem

variable (p : Problem)

abbrev state (j : ℕ) := Cursor.step^[j] p.initial

theorem succ (j : ℕ) : p.state (j+1) = (p.state j).step :=
  Function.iterate_succ_apply' _ _ _

theorem done (j : ℕ) : (p.state j).closed ∨ (p.state j).fuel + j ≤ p.count := by
  induction j with
  | zero => exact Or.inr le_rfl
  | succ j ih =>
    rw [p.succ,Cursor.step]
    split
    · exact Or.inl ‹_›
    next h =>
      right
      have := ih.resolve_left h
      change (p.state j).fuel - 1 + (j + 1) ≤ _
      have := (p.state j).pos
      omega

abbrev returning (k : ℕ) := (p.state (p.count - k)).output

theorem start : p.returning 0 = [] := by
  apply Cursor.empty
  apply (p.done _).resolve_right
  have := (p.state p.count).pos
  rw [Nat.sub_zero]
  omega

theorem final : p.returning p.count =
    socleRows p.v.D p.π p.onto p.s p.full p.t p.ker p.free p.bounded := by
  unfold returning
  rw [Nat.sub_self]
  rfl

end Problem

end Socle

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
