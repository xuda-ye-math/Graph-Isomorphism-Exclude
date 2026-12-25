module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankDelete
public import Isomorphism.LogSquared.CoordinateRAM.PointRankMarked

@[expose] public section

/-! # Read a padded permutation by testing the original location of each inverse-table entry -/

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

open GI.FiniteAlgebra.Transport GI.LogSquared.Positions.Mixed.Passive
open GI.LogSquared.Positions.Mixed.Passive.DualAxis GI.LogSquared.FrameRAM
attribute [local instance] rowBase rowTower

open PrefixRead BranchPlan.Reached GI.LogSquared.Positions

open scoped _root_.Classical

theorem inverseMask (t : Query) (B : Finset t.node.v.P.I) (g : HeavyProduct t.a.D)
    (j : Fin t.a.points.length) :
    (action t.a (t.masked B g))⁻¹ j =
      if t.marked B (t.a.atIndex j) then j else (action t.a g)⁻¹ j := by
  let c := t.a.atIndex j
  split
  · next e =>
    apply Fin.ext
    symm
    apply (t.a.full_test (assignment t.a.D (t.masked B g)) j j).mp
    rw [t.a.lifted_test,t.base_delete B g c e,mul_one]
    exact ⟨rfl,rfl⟩
  next e =>
    let k := (action t.a g)⁻¹ j
    have h := (t.a.full_test (assignment t.a.D g) j k).mpr rfl
    apply Fin.ext
    symm
    apply (t.a.full_test (assignment t.a.D (t.masked B g)) j k).mp
    rw [t.a.lifted_test,t.base_keep B g c e]
    exact (t.a.lifted_test _ _ _).mp h

theorem clipped (h : Displayed Γ q) (B : ∀ i, Finset (q i).node.v.P.I)
    (mask : Node.Mask Γ (fun i => (q i).node) (fun i => (q i).sitesAt) B)
    (g : ∀ i, HeavyProduct (q i).a.D) (hg : Scan.Table Γ (fun i => action (q i).a (g i))) :
    Scan.Table Γ (fun i => action (q i).a ((q i).masked (B i) (g i))) := by
  let n := fun i => (q i).a.points.length
  have hn := h.board.names.total
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hm : Node.Mask (Γ.bindFin n) (fun z => (q z.1).node)
      (fun z => (q z.1).sitesAt) (fun z => B z.1) := by
    intro β Δ e u
    exact mask (e := Sigma.fst ∘ e) ⟨u.port ∘ some,fun r i => u.value (some r) i⟩
  have j := Num.finIndex Γ n
  have v := (h.board.names.toLengths.pull inc).locate Sigma.snd j
  have test := markedBit (h.pull inc) (fun z => B z.1) hm _ v
  have old := ((hg.inv hn).liftFin n).apply (j := Sigma.snd) j
  have back : Scan.Table Γ (fun i => (action (q i).a ((q i).masked (B i) (g i)))⁻¹) := by
    apply Scan.table hn
    apply (Num.iteEq test (Num.const _ 1) j old).congr
    intro z
    simp only [inverseMask,bit_eq,apply_ite Fin.val,Function.comp_apply]
  exact Word.congr (back.inv hn) fun i => congrArg (Codec.permutation _).put (inv_inv _)

theorem cuts (h : Displayed Γ q) :
    Node.Model.Cuts Γ (a := fun i => (q i).node) (fun i => (q i).world)
      (fun i => (q i).sitesAt) := by
  intro β Δ e inc B mask g hg
  exact clipped (h.pull inc) B mask (fun i => (g i).1) hg

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
