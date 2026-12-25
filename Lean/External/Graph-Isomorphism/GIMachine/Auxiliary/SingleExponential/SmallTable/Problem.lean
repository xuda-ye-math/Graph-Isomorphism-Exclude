module

public import GIMachine.Auxiliary.SingleExponential.Components.Service
public import GIReduce.Auxiliary.SingleExponential.SmallTable.Price

@[expose] public section

/-!
# The ordered answer on the small faithful domain

Zero letters force a trivial group. In this case the only possible
permutation on the rows is the identity, so it suffices to read the
diagonal, including the vacuous diagonal of an empty table.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Tables
open GI.Tables.SingleExponential

namespace Problem

variable (q : Problem)

def number : Numbered q.s q.s q.G where
  action := q.u
  injective := q.faithful
  gens := q.gens
  generated := q.top
  classBound := GammaHat.of_injective q.u q.faithful (GammaHat.perm (by simp))

def passes : Prop := ∀ i : q.Index, (q.t.cell i i).isSome = true

def zero : Answer q.G :=
  open Classical in
  if q.passes then some ⟨[],1⟩ else none

theorem unique (hs : q.s = 0) (g : q.G) : g = 1 := by
  apply q.faithful
  ext i
  have := i.isLt
  omega

theorem zero_member (hs : q.s = 0) (a : Answer q.G) (g : q.G) :
    g ∈ (GeneratorCoset.interpret a).solutions ↔ a.isSome = true := by
  cases a with
  | none => exact iff_of_false id (by simp)
  | some z =>
    refine iff_of_true ?_ rfl
    change g * z.rep⁻¹ ∈ listGroup z.generators
    rw [q.unique hs (g * z.rep⁻¹)]
    exact Subgroup.one_mem _

theorem zero_good (hs : q.s = 0) : q.t.Good q.s q.zero := by
  refine ⟨?_,?_⟩
  · ext g
    rw [q.zero_member hs,q.unique hs g]
    change q.zero.isSome = true ↔ ∀ i,
      (1 : q.G) ∈ (GeneratorCoset.interpret (q.t.cell i (q.t.action.act i 1))).solutions
    simp only [RightAction.act_one,q.zero_member hs]
    change q.zero.isSome = true ↔ q.passes
    unfold zero
    split <;> simp_all
  intro z hz
  unfold zero at hz
  split at hz
  · obtain rfl := Option.some.inj hz
    exact Nat.zero_le _
  contradiction

def solve : Answer q.G :=
  if hs : q.s = 0 then q.zero else Plan.answer q.number q.t (Nat.pos_of_ne_zero hs)

theorem good : q.t.Good q.s q.solve := by
  unfold solve
  split
  · exact q.zero_good ‹_›
  exact Plan.good _ _ _

end Problem

end GI.RAM.Auxiliary.SingleExponential.SmallTable
