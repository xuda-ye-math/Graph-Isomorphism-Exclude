module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankTest
public import Isomorphism.LogSquared.CoordinateRAM.PointOrderDigest

@[expose] public section

/-! # Solve displayed frame comparisons when the label group fits the caller budget -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

namespace Query
attribute [local instance] base extension
variable {q : α → Query}

open GI.FiniteAlgebra.Transport
open scoped _root_.Classical

def candidates (t : Query) (m : ℕ) :=
  Enumeration.words (heavySeeds t.a.D).entries m

def accepted (t : Query) (m : ℕ) :=
  (t.candidates m).filter fun g => decide (g ∈ t.wanted)

theorem accepted_iff (t : Query) (m : ℕ) (hm : Nat.card (HeavyProduct t.a.D) ≤ m)
    (g : HeavyProduct t.a.D) : g ∈ t.accepted m ↔ g ∈ t.wanted := by
  let _ := product_finite t.a.D
  have all : g ∈ t.candidates m :=
    (Enumeration.complete hm _ _).mpr (by
      rw [(heavySeeds t.a.D).top]
      exact Subgroup.mem_top _)
  simp only [accepted,List.mem_filter,all,true_and,decide_eq_true_eq]

theorem candidateList (h : Displayed Γ q) {m : α → ℕ} (hm : Num Γ m)
    (small : ∀ i, Nat.card (HeavyProduct (q i).a.D) ≤ m i) :
    PermList Γ (fun i => ((q i).candidates (m i)).map (q i).view.act) := by
  let _ : ∀ i, Finite (HeavyProduct (q i).a.D) := fun i => product_finite (q i).a.D
  have z := seed h.board.names h.board.tests
  have e := GI.RAM.QuarticProjection.enumerate (G := fun i => HeavyProduct (q i).a.D)
    (fun i => action (q i).a) (fun i => faithful (q i).a) h.board.names.total hm small
    (fun i => (heavySeeds (q i).a.D).entries) z
  apply Word.congr e
  intro i
  simp only [view_act]
  rfl

theorem filterList (h : Displayed Γ q) {m : α → ℕ} (hm : Num Γ m)
    (small : ∀ i, Nat.card (HeavyProduct (q i).a.D) ≤ m i) :
    PermList Γ (fun i => ((q i).accepted (m i)).map (q i).view.act) := by
  let v := fun i => (q i).view
  let l := fun i => (q i).candidates (m i)
  let n := fun i => (l i).length
  have hn : Num Γ (fun i => (v i).n) := h.board.names.total
  have hs := candidateList h hm small
  have u := Atom.Probe.read v l hn hs
  apply Atom.Probe.filter v l (fun i g => decide (g ∈ (q i).wanted)) hn hs
  have w : Scan.Table (Γ.bindFin n)
      (fun z => action (q z.1).a ((l z.1).get z.2)) := by
    apply Word.congr u
    intro z
    simp only [v,view_act]
    rfl
  have k := h.pull (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  exact (k.check _ w).congr fun z => congrArg bit decide_eq_true_eq.symm

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
