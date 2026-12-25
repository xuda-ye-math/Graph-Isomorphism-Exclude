module

public import Isomorphism.LogSquared.CoordinateRAM.PointNameCosets
public import Isomorphism.LogSquared.CoordinateRAM.NameAllowance

@[expose] public section

/-! # Compute the actual heavy-name transversal and stabilizer with any adequate cap -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.RAM.First.Affine.Chart

variable (a : PointBoard)

theorem nameLimit (h : Fintype.card a.X ≤ a.u) : a.fixedGroup.index ≤ a.costNames :=
  name_bound a.D a.upper.subtype h

theorem nameOrder (h : Fintype.card a.X ≤ a.u) {m : ℕ} (hm : a.costNames ≤ m) :
    tails a.fixedGroup (nameTest a.D a.upper.subtype) (nameTest_iff a.D a.upper.subtype)
      a.sources m = a.representatives ∧
    smallGenerators a.fixedGroup (nameTest a.D a.upper.subtype) (nameTest_iff a.D a.upper.subtype)
      a.sources m = a.stabilizers := by
  let _ := a.upper_finite
  exact sameScan a.fixedGroup _ (nameTest_iff a.D a.upper.subtype) a.sources a.sources_top
    ((a.nameLimit h).trans hm) (a.nameLimit h)

theorem Names.scan (h : Names Γ x) (hu : ∀ i, Fintype.card (x i).X ≤ (x i).u)
    {m : α → ℕ} (hm : Num Γ m) (cap : ∀ i, (x i).costNames ≤ m i)
    (hs : PermList Γ (fun i => (x i).sources.map (x i).faithfulAction)) :
    PermList Γ (fun i => (x i).representatives.map (x i).faithfulAction) ∧
    PermList Γ (fun i => (x i).stabilizers.map (x i).faithfulAction) := by
  let _ : ∀ i, Finite (x i).upper := fun i => (x i).upper_finite
  let K := fun i => (x i).fixedGroup
  let f := fun i => (x i).faithfulAction
  let s := fun i => (x i).sources
  let t := fun i => nameTest (x i).D (x i).upper.subtype
  have ok := fun i => nameTest_iff (x i).D (x i).upper.subtype
  have bound := fun i => ((x i).nameLimit (hu i)).trans (cap i)
  constructor
  · apply Word.congr (Solvable.Selection.tails_word K f s t ok h.total hm hs bound h.matches)
    exact fun i => congrArg (Codec.permutation _).list.put
      (congrArg (List.map (f i)) ((x i).nameOrder (hu i) (cap i)).1)
  · apply Word.congr (Solvable.Selection.small_word K f s t ok h.total hm hs bound h.matches)
    exact fun i => congrArg (Codec.permutation _).list.put
      (congrArg (List.map (f i)) ((x i).nameOrder (hu i) (cap i)).2)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
