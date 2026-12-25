module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Problem
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Zero
public import GIReduce.Vector.Affine.Quartic.Principal

@[expose] public section

/-!
# The exact requests and values at each projected pair
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers


open GI.Faithful.Ordinary.TopPrincipal
open GI.RAM.First.Quartic.Inflation.Affine.Induced

/-- The output of the chief scan together with its homogeneous solver. -/
structure Board where
  b : Problem
  D : GI.Vector.Affine.Frame.Chief.Descent b.M
  pair : b.M.VectorPair
  A : Last b.s.F b.s.c D.last
  exact : ∀ y, b.s.valid (A y) → y.Good ((A y).run b.s.f)
  correct : b.s.T.Correct
  priced : b.s.T.Priced

namespace Board

variable (z : Board)

abbrev s := z.b.s
abbrev C := z.D.last
abbrev u := z.b.u.comp z.C.embed
abbrev v := view z.b.view z.C
abbrev Row := z.C.Row
abbrev left (i : z.Row) := z.C.row z.pair.source i
abbrev right (i : z.Row) := z.C.row z.pair.target i

abbrev plan := TopPrincipal.Quartic.run z.b.hg z.b.hz z.b.ht z.b.H z.s.T z.D z.pair z.A
abbrev batch := (z.C.batch z.pair.source z.pair.target).substitute z.A
abbrev cells := z.batch.run z.s.f
abbrev rest := TopPrincipal.finish z.b.hg z.b.hz z.b.ht z.b.H z.s.T z.C z.cells

theorem plan_trace :
    z.s.trace z.plan = z.s.trace z.batch ++ z.s.trace z.rest := by
  simp only [Port.trace,plan,TopPrincipal.Quartic.run,Query.requests,Query.requests_bind,
    List.append_nil,List.map_append]

theorem plan_answer : z.plan.run z.s.f = (z.rest.run z.s.f).data := by
  simp only [plan,TopPrincipal.Quartic.run,Query.run_bind,Query.run]

variable (hf : z.s.valid z.plan)

include hf in
theorem accepted : z.s.valid z.batch ∧ z.s.valid z.rest := by
  simp only [Port.valid,plan,TopPrincipal.Quartic.run,Query.requests,Query.requests_bind,
    List.append_nil] at hf
  exact ⟨fun q h => hf q (List.mem_append_left _ h),fun q h => hf q (List.mem_append_right _ h)⟩

include hf in
theorem grid_good : z.C.GoodGrid z.pair.source z.pair.target z.cells := by
  have h := (z.accepted hf).1
  unfold cells batch
  rw [Query.run_substitute]
  apply z.C.batch_exact
  intro y hy
  exact z.exact y fun q hq => h q (by
    unfold batch
    rw [Query.requests_substitute]
    exact List.mem_flatMap.mpr ⟨y,hy,hq⟩)

variable (i j : z.Row)

abbrev cell := (z.C.child.onePair (z.left i) (z.right j)).substitute z.A

theorem requests : z.batch.requests z.s.f = z.C.pairs.flatMap
    (fun p => (z.cell p.1 p.2).requests z.s.f) := by
  unfold batch
  simp only [Query.requests_substitute,GI.Vector.Affine.Frame.Restriction.batch,
    Tables.Collect.requests,List.flatMap_assoc,cell]
  rfl

theorem cell_value : z.cells (i,j) = (z.cell i j).run z.s.f := by
  unfold cells batch cell
  rw [Query.run_substitute,Query.run_substitute]
  exact Tables.Collect.at_index _ _ _ _ (z.C.covers i j)

theorem cell_log :
    z.C.pairs.flatMap (fun p => z.s.trace (z.cell p.1 p.2)) = z.s.trace z.batch := by
  unfold Port.trace
  rw [z.requests,List.map_flatMap]

include hf in
theorem cell_valid : z.s.valid (z.cell i j) := by
  intro q hq
  apply (z.accepted hf).1 q
  rw [z.requests]
  exact List.mem_flatMap.mpr ⟨(i,j),z.C.covers i j,hq⟩

end Board

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
