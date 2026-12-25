module

public import Isomorphism.LogSquared.DigitRAM.Decide
public import Isomorphism.LogSquared.AffineRAM.Sift

@[expose] public section

/-! # Reading a common base, its induced action and the assignment grid -/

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
namespace MatrixJob

open GI.RAM.First.Quartic.Inflation.Affine.Seed (matrix)
structure Layout (Γ : Formula.Context α) (y : α → MatrixJob j r) : Prop where
  site : Site.Shown Γ (fun i => (y i).s)
  degree : Num Γ (fun i => (y i).m)
  rows : Num Γ (fun i => (y i).t.rows)
  gens : PermList Γ (fun i => (y i).R.gens.map (y i).R.action)
  image : PermList Γ (fun i => (y i).R.gens.map ((y i).act.comp (y i).f))
  cells : Word Γ (fun i => matrix (y i).s.R (y i).t)

open GI.RAM.First.Quartic.Inflation.Affine.Seed (matrix independent independent_word)
open GI.Quartic.TableRAM (shrinkWord)
variable {y : α → MatrixJob j r} (h : Layout Γ y)
include h

theorem Layout.reindex {β : Type} (e : β → α) :
    Layout (Γ.reindex e) (fun i => y (e i)) :=
  ⟨h.site.pull e ⟨id,fun _ _ => rfl⟩,h.degree.reindex e,h.rows.reindex e,
    h.gens.reindex e,h.image.reindex e,h.cells.reindex e⟩

theorem Layout.whole : Word Γ (fun i => Pullback.coset (y i).R.action
    (Tables.Input.whole (y i).R)) :=
  Intersection.all_word (fun i => (y i).R.gens) (fun i => (y i).R.action) h.degree h.gens

theorem Layout.mapped : Word Γ (fun i => Pullback.coset ((y i).act.comp (y i).f)
    (Tables.Input.whole (y i).R)) :=
  Intersection.all_word (fun i => (y i).R.gens) (fun i => (y i).act.comp (y i).f)
    (h.rows.add (h.rows.mul h.site.data.data.degree)) h.image

theorem Layout.aligned (hp : ∀ i, 1 ≤ (y i).t.rows)
    (a : ∀ i, (y i).t.Assignment)
    (ha : Word Γ (fun i => Pullback.coset (y i).act (a i).coset)) (K : Cyclic.Block) :
    Plays Γ (fun i => ((y i).trial (hp i) (a i)).log K)
      (fun i => Pullback.reply (y i).R.action ((y i).result (hp i) (a i) K)) := by
  let t := fun i => (y i).trial (hp i) (a i)
  have b : Trial.Written Γ t :=
    ⟨h.site,h.rows,h.mapped.congr fun i =>
      GI.LogSquared.Wide.Wire.projected_coset (y i).act (y i).f _,ha⟩
  apply (b.played K).finish
  intro β e hw
  exact Jobs.ChartRAM.Replies.pullAnswer (fun i => (y (e i)).R.action)
    (fun i => (y (e i)).act) (fun i => (y (e i)).R.injective)
    (fun i => (t (e i)).inj) (h.degree.reindex e)
    ((h.rows.add (h.rows.mul h.site.data.data.degree)).reindex e)
    (fun i => (y (e i)).f) (fun i => Tables.Input.whole (y (e i)).R)
    (fun i => (t (e i)).restore K) (h.whole.reindex e) (h.mapped.reindex e) hw

end MatrixJob

end GI.LogSquared.DigitRAM.Fiber
end
