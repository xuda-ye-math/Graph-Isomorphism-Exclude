module

public import Isomorphism.LogSquared.CoordinateRAM.PointDispatch

@[expose] public section

/-! # Reduce row products to the retained slots -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

namespace JobTape
open GI.RAM.First.Quartic.OrbitScan GI.Vector.Coordinates PositionTape

def ReadsPlainProducts : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ z : ∀ b, (branch (y b) (i b)).plain,
      Branch.TestAt Γ (fun b => branch (y b) (i b)) (fun b => (y b).act)
        (fun b => .inr (z b))

theorem lightTest {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
    (z : ∀ i, (branch (y i) (r i)).shard) :
    Branch.TestAt Γ (fun i => branch (y i) (r i)) (fun i => (y i).act)
      (fun i => .inl (z i)) := by
  intro hz t ht k l hk hl
  have ha : Spectral.At Γ (fun i => (y i).D.activeRows) (fun i => (z i).val.val) := by
    obtain ⟨j,hj,he⟩ := hz
    refine ⟨j,hj,fun i => (he i).trans ?_⟩
    rfl
  with_reducible_and_instances exact signed h r hr z ha t ht k l hk hl

theorem stationary (plain : ReadsPlainProducts) : ReadsStationary := by
  intro α Γ y h l i hi u
  unfold ReadsPlainProducts at plain
  with_reducible_and_instances
    refine Branch.dispatch (b := fun j => branch (y j) (i j)) (fun j => (y j).act) ?_ ?_ ?_
    · intro x hx
      exact compression (layers h) (fun j => baseSlot (y j) (i j) (x j)) hx
    · intro β Δ e inc z
      exact lightTest (h.pull e inc) (fun j => i (e j)) (hi.weaken inc) z
    · intro β Δ e inc
      exact plain _ (h.pull e inc) (l.pull e inc) (fun j => i (e j)) (hi.weaken inc)
        (pullCut i u inc)

theorem recoverPlain (p : ReadsPlainProducts) (o : ReadsObserved) : Renders :=
  recoverFixed (stationary p) o

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
