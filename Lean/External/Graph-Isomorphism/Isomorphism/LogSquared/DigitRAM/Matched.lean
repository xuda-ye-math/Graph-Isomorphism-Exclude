module

public import Isomorphism.LogSquared.DigitRAM.Layout

@[expose] public section

/-! # The greedy branch uses the very assignment read by the matrix program -/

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

open GI.RAM.First.Quartic.Inflation.Affine.Seed (matrix independent independent_word)
open GI.Quartic.TableRAM (shrinkWord)
variable {y : α → MatrixJob j r} (h : Layout Γ y)
include h

open GI.RAM.Quartic

theorem Layout.tag : Word Γ (fun i => Meet.tag (independent (y i).s.R (y i).t)) :=
  independent_word (fun i => (y i).s.R) (fun i => (y i).t)
    h.site.data.data.degree h.rows h.cells

theorem Layout.absent : Num Γ (fun i => bit ((y i).t.find = none)) := by
  let n := fun i => (y i).t.rows + (y i).t.rows * (y i).s.u.m
  have f := Solvable.absent (fun i => MonoidHom.id (Perm (n i)))
    (fun i => independent (y i).s.R (y i).t)
    (h.tag.congr fun i => WindowCall.plain_reply _)
  apply f.congr
  intro i
  apply congrArg bit
  apply propext
  rw [independent]
  split <;> rename_i hx <;> simp [hx]

theorem Layout.found (K : Cyclic.Block) (hp : ∀ i, 1 ≤ (y i).t.rows)
    (σ : ∀ i, Perm (y i).t.rows) (e : ∀ i, (y i).t.find = some (σ i)) :
    Plays Γ (fun i => (y i).log K)
      (fun i => Pullback.reply (y i).R.action ((y i).run K).2) := by
  let a := fun i => (y i).t.success (e i)
  have b : Word Γ (fun i => Pullback.coset (y i).act (a i).coset) := by
    apply (h.tag.drop (Num.const _ 1)).congr
    intro i
    rw [independent]
    split
    next hf => rw [e i] at hf; contradiction
    next hf => cases Option.some.inj (hf.symm.trans (e i)); rfl
  have ha (i : α) : (y i).run K =
      (((y i).trial (hp i) (a i)).log K,(y i).result (hp i) (a i) K) := by
    rw [run,dite_eq_left (hp i)]
    split
    next hf => rw [e i] at hf; contradiction
    next hf => cases Option.some.inj (hf.symm.trans (e i)); rfl
  apply (h.aligned hp a b K).congr
  · exact fun i => (congrArg Prod.fst (ha i)).symm
  exact fun i => congrArg (Pullback.reply _) (congrArg Prod.snd (ha i)).symm

end MatrixJob

end GI.LogSquared.DigitRAM.Fiber
end
