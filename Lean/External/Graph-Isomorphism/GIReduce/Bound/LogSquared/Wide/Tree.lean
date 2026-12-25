module

public import GIReduce.Bound.LogSquared.Wide.StairResume
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Root
public import GIReduce.Bound.Ordinary.Enlarge.Terminal
public import GITheory.FPT.Height

@[expose] public section

/-!
# A single account for all structural tasks

Use a subtype of the root packets throughout the tree. Its degree
certificate does not depend on the number of previous calls. The
charge and the number of calls have different size arguments.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

abbrev Limited (F : Frame j) (c : Rules) (w u : ℕ) :=
  {z : Packet F c w // j.Compact → d+2+z.val.sourceDegree ≤ (d+2+j.degree)^u}

abbrev reply (z : Limited F c w u) := z.val.val.Reply
abbrev valid (z : Limited F c w u) := z.val.val.Good

structure Tree (F : Frame j) (c : Rules) (w u : ℕ) where
  B : Branch.{i,k,0}
  root : B.Node
  label : B.label root = F.taskLabel
  mass : B.mass root = F.taskMass
  result : B.Reply root = j.Reply
  good : ∀ y, B.Good root y → j.Good (cast result y)
  program : B.Program (reply (F := F) (c := c) (w := w) (u := u))

namespace Tree

variable (A : Tree F c w u) (f : ∀ z : Packet F c w, z.val.Reply)

def internal : Query (reply (F := F) (c := c) (w := w) (u := u)) j.Reply :=
  (A.program.execute A.root).bind fun y => .done (cast A.result y)

def run : Query (fun z : Packet F c w => z.val.Reply) j.Reply :=
  A.internal.reindex Subtype.val

theorem correct (hc : A.program.Correct valid)
    (hf : ∀ z ∈ A.run.requests f, z.val.Good (f z)) :
    j.Good (A.run.run f) := by
  rw [run,Query.reindex_run]
  rw [run,Query.reindex_requests] at hf
  simp only [internal,Query.run_bind,Query.run]
  simp only [internal,Query.requests_bind,Query.requests,List.append_nil] at hf
  apply A.good
  apply A.program.correct _ _ hc
  intro z hz
  exact hf z.val (List.mem_map.mpr ⟨z,hz,rfl⟩)

theorem count (main : GI.CFSG) (hb : A.program.Balanced) :
    A.program.count (fun z => f z.val) A.root ≤ j.measure^HeightScale.visitExponent := by
  apply A.program.count_pow A.root _ hb (K := HeightScale.rankPower)
  · exact (by decide : 1 ≤ 16).trans j.min_measure
  · rw [A.label]
    intro he
    cases he
  · rw [A.label]
    exact (Nat.le_succ _).trans (F.taskLabel_rank main.factors main.outer_estimates)
  · rw [A.mass]
    exact_mod_cast F.taskMass_degree.trans (Nat.pow_le_pow_left j.degree_le_measure 2)
  · exact le_rfl

end Tree
end GI.LogSquared.Wide
end
