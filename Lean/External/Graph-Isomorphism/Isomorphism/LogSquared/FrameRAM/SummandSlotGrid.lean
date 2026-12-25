module

public import Isomorphism.LogSquared.FrameRAM.RegularOrder
public import Isomorphism.LogSquared.FrameRAM.SummandSlot
public import Isomorphism.LogSquared.CoordinateRAM.PointTowerDigits

@[expose] public section

/-! # Row and column numbers of a pair in two displayed alphabets -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Slot
namespace Grid
variable {A B : Type} (a : CoverTable A) (b : CoverTable B)

def pos : A × B ≃ Fin (a.rows.length * b.rows.length) :=
  ((RegularOrder.number a).prodCongr (RegularOrder.number b)).trans finProdFinEquiv

def table : CoverTable (A × B) where
  rows := List.ofFn (pos a b).symm
  all x := List.mem_ofFn.mpr ((pos a b).symm.surjective x)
  unique := List.nodup_ofFn.mpr (pos a b).symm.injective

theorem count : (table a b).rows.length = a.rows.length * b.rows.length :=
  List.length_ofFn

theorem code (x : A × B) : Roster.rank (table a b) x = (pos a b x).val := by
  let j := (pos a b x).cast (count a b).symm
  have e : (table a b).rows.get j = x := by
    simp only [table,List.get_eq_getElem,List.getElem_ofFn,j]
    exact (pos a b).symm_apply_apply x
  exact (congrArg (Roster.rank (table a b)) e.symm).trans (Roster.rank_at _ j)

theorem split {X Y : α → Type} (a : ∀ i, CoverTable (X i)) (b : ∀ i, CoverTable (Y i))
    (hb : Num Γ (fun i => (b i).rows.length)) (x : ∀ i, X i × Y i)
    (hx : Num Γ (fun i => Roster.rank (table (a i) (b i)) (x i))) :
    Num Γ (fun i => Roster.rank (a i) (x i).1) ∧ Num Γ (fun i => Roster.rank (b i) (x i).2) := by
  let y := fun i => (RegularOrder.number (a i) (x i).1,RegularOrder.number (b i) (x i).2)
  obtain ⟨l,r⟩ := CoordinatePlay.TowerReduction.splitIndex hb
    (fun i => finProdFinEquiv (y i)) (hx.congr fun i => code _ _ _)
  exact ⟨l.congr fun i => congrArg (fun z => z.1.val) (finProdFinEquiv.symm_apply_apply (y i)),
    r.congr fun i => congrArg (fun z => z.2.val) (finProdFinEquiv.symm_apply_apply (y i))⟩

end Grid
end Slot

end Summand

end Node

end GI.LogSquared.FrameRAM
end
