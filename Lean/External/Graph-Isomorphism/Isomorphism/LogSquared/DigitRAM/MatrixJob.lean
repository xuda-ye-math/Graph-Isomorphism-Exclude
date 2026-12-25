module

public import Isomorphism.LogSquared.DigitRAM.Compare
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Intersection
public import GIMachine.Quartic.Affine.Seed.Assignment

@[expose] public section

/-! # A common positive-rank matrix solver for the chart and its induced action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM.Fiber
open GI.Vector.Affine GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Faithful
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Vector.Affine.Frame.Coordinate
open GI.LogSquared.ScalarTable
variable {p d r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (A : Central.Pack N.initial Chief.tablePower r)
    (hs : N.action.Simple) (x : N.VectorPair)
set_option maxRecDepth 3500
set_option maxHeartbeats 700000

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}

open GI.LogSquared.Wide.Change GI.LogSquared.ProjectionRAM
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.QuarticProjection.Inflation.Chief (outer)
open GI.RAM.QuarticProjection.Listed.Anchor (local_table)
open GI.RAM.First.Quartic.LabelScheme
open GI.Quartic.Large.Linear


open GI.Tables

structure MatrixJob (j r : ℕ) where
  s : Site j r
  G : Type
  [group : Group G]
  m : ℕ
  R : Numbered m m G
  t : Tables.Grid s.u.M.G
  small : t.rows ≤ s.k
  f : G →* Wreath s.u.M.G (Fin t.rows)

attribute [instance] MatrixJob.group

namespace MatrixJob
variable (y : MatrixJob j r)

abbrev l := (Tables.Input.whole y.R).project y.f
abbrev act := Wreath.numbered y.t.rows y.s.u.u

def trial (hp : 1 ≤ y.t.rows) (a : y.t.Assignment) : Trial j r :=
  ⟨y.s,y.t.rows,hp,y.small,y.l,a.coset⟩

def target : Set y.G := {g | ∀ i, (y.f g).base i ∈ entries y.t.cell i ((y.f g).outer⁻¹ i)}

structure Valid : Prop where
  rectangle : Rectangle (entries y.t.cell)
  stable : ∀ i j g h, ScalarTable.joint y.s.A g = ScalarTable.joint y.s.A h →
    g ∈ entries y.t.cell i j → h ∈ entries y.t.cell i j

variable (hy : y.Valid) (hp : 1 ≤ y.t.rows) (a : y.t.Assignment) (K : Cyclic.Block)
include hy in
theorem lifted :
    (GeneratorCoset.interpret ((y.trial hp a).restore K)).solutions =
      y.l.solutions ∩ a.coset.solutions := by
  rw [Trial.restored]
  refine congrArg (y.l.solutions ∩ ·) (Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _))
  rintro x ⟨z,hz,he⟩
  have ho := congrArg Wreath.outer he
  change z.outer = x.outer at ho
  erw [a.coset_iff hy.rectangle] at hz ⊢
  intro i
  have ht := hz i
  rw [ho] at ht
  refine hy.stable _ _ _ _ ?_ ht
  rw [← y.s.H.decode_project,← y.s.H.decode_project]
  exact congrArg y.s.H.decode (congrFun (congrArg Wreath.base he) i)

def lift := Lifts.compute y.R.action y.act y.R.injective
  (Wreath.numbered_injective _ _ y.s.u.view.faithful) y.f y.R.gens

def result := y.lift.pullAnswer 1 ((y.trial hp a).restore K)

include hy in
theorem exact : (GeneratorCoset.interpret (y.result hp a K)).solutions = y.target := by
  have he := y.lifted hy hp a K
  have hs := he.le.trans Set.inter_subset_left
  rw [l,GeneratorCoset.project_correct] at hs
  refine (y.lift.pullAnswer_exact 1 _ hs).trans ?_
  ext g
  change g ∈ (Tables.Input.whole y.R).solutions ∧ y.f g ∈
    (GeneratorCoset.interpret ((y.trial hp a).restore K)).solutions ↔ _
  erw [he,Set.mem_inter_iff,a.coset_iff hy.rectangle]
  have h := Tables.Input.whole_mem y.R g
  refine ⟨fun h => h.2.2,fun hg => ⟨h,?_,hg⟩⟩
  rw [l,GeneratorCoset.project_correct]
  exact Set.mem_image_of_mem _ h

end MatrixJob

end GI.LogSquared.DigitRAM.Fiber
end
