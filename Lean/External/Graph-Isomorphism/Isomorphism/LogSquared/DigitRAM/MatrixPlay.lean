module

public import Isomorphism.LogSquared.DigitRAM.Matched

@[expose] public section

/-! # The full job, including empty and inconsistent grids and output compression -/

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

theorem Layout.positive (K : Cyclic.Block) (hp : ∀ i, 1 ≤ (y i).t.rows) :
    Plays Γ (fun i => (y i).log K)
      (fun i => Pullback.reply (y i).R.action ((y i).run K).2) := by
  apply Plays.cases h.absent
  · let e := @Subtype.val α (fun i => (y i).t.find = none)
    have hv (i : {i // (y i).t.find = none}) : (y (e i)).run K = ([],none) := by
      rw [run,dite_eq_left (hp _)]
      split
      · rfl
      next he => cases (show (y (e i)).t.find = none from i.property).symm.trans he
    apply (Plays.done (Word.bit (Γ.reindex e) false)).congr
    · exact fun i => (congrArg Prod.fst (hv i)).symm
    exact fun i => congrArg (Pullback.reply _) (congrArg Prod.snd (hv i)).symm
  let e := @Subtype.val α (fun i => ¬ (y i).t.find = none)
  choose σ hσ using fun i => Option.ne_none_iff_exists.mp
    (show (y (e i)).t.find ≠ none from i.property)
  exact (h.reindex e).found K (fun i => hp (e i)) σ (fun i => (hσ i).symm)

theorem Layout.played (K : Cyclic.Block) :
    Plays Γ (fun i => (y i).log K)
      (fun i => Pullback.reply (y i).R.action ((y i).answer K)) := by
  suffices p : Plays Γ (fun i => (y i).log K)
      (fun i => Pullback.reply (y i).R.action ((y i).run K).2) by
    apply p.finish
    intro β e hw
    exact shrinkWord (fun i => (y (e i)).R) (fun i => ((y (e i)).run K).2)
      (h.degree.reindex e) hw
  have flag : Num Γ (fun i => bit (1 ≤ (y i).t.rows)) :=
    (bit_not (bit_isZero h.rows)).congr fun _ => congrArg bit (propext Nat.pos_iff_ne_zero.symm)
  apply Plays.cases flag
  · let e := @Subtype.val α (fun i => 1 ≤ (y i).t.rows)
    exact (h.reindex e).positive K (fun i => i.property)
  let e := @Subtype.val α (fun i => ¬ 1 ≤ (y i).t.rows)
  apply (Plays.done ((Word.bit (Γ.reindex e) true).append (h.whole.reindex e))).congr
  · intro i
    rw [log,run,dite_eq_right (show ¬ 1 ≤ (y (e i)).t.rows from i.property)]
  intro i
  dsimp only [Function.comp_apply]
  rw [run,dite_eq_right (show ¬ 1 ≤ (y (e i)).t.rows from i.property)]
  rfl

end MatrixJob

end GI.LogSquared.DigitRAM.Fiber
end
