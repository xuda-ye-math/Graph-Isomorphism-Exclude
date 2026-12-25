module

public import Isomorphism.LogSquared.CoordinateRAM.NaturalRows

@[expose] public section

/-! # Compute stabilizers of the exact tuple list in a natural matrix cover -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


namespace MatrixPlay
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Wire.ModelPlay
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Matrix
open scoped MatrixGroups

variable {B : α → Format} {m : α → ℕ}
    {I : α → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (o : ∀ i, I i ≃ Fin (m i)) (s : Space Γ B m)

variable {H : ∀ i, Subgroup (GL (I i) (B i).K)} {table : ∀ i, List (H i)}
    (w : Archive.Visible Γ (fun i (g : H i) =>
      (B i).matrix (unlabel (o i).symm g.val)) table)
include s w

theorem naturalTests : TensorPlay.FixesItem Γ table
    (fun i => Readout.rows (B i).table (o i)) := by
  intro β Δ e u j r hj hr
  have v : Line Δ (fun z => B (e z)) (fun z => m (e z))
      (fun z => ((Readout.rows (B (e z)).table (o (e z))).get (r z)) ∘ (o (e z)).symm) :=
    ((naturalRows o s).pull e u.port u.value).get r hr
  have a : Grid Δ (fun z => B (e z)) (fun z => m (e z))
      (fun z => unlabel (o (e z)).symm ((table (e z)).get (j z)).val) :=
    (w.pull e u.port u.value).get j hj
  have t := ColumnPlay.spacePull s u
  apply ((a.mulVec v t).eq v t).congr
  intro z
  exact congrArg bit (propext (naturalFix (o (e z)) ((table (e z)).get (j z)) _))

open GI.LogSquared.Classical.Twist.Data
variable [∀ i, Fintype (B i).K] {h : α → ℕ}

theorem searchTests (hh : Num Γ h) (large : ∀ i, 1 < Fintype.card (I i → (B i).K))
    (pos : ∀ i, 0 < h i) :
    let ts := fun i => tuples (Readout.rows (B i).table (o i))
      (searchLength (Fintype.card (I i → (B i).K)) (h i))
    Num Γ (fun i => (ts i).length) ∧ TensorPlay.FixesItem Γ table ts := by
  have v := naturalRows o s
  have n := naturalCount o s
  have d := TensorPlay.searchDepth n hh large
  have p : Num Γ (fun i => (Readout.rows (B i).table (o i)).length ^
      searchLength (Fintype.card (I i → (B i).K)) (h i)) := by
    apply (TensorPlay.searchSize n hh large pos).congr
    intro i
    rw [rowsCard]
  refine ⟨p.congr fun _ => (tuples_size ..).symm,
    TensorPlay.tupleFix (table := table) (l := fun i => Readout.rows (B i).table (o i))
      (naturalTests o s w) v.count d p ?_⟩
  intro i
  rw [rowsCard]
  exact Nat.zero_lt_of_lt (large i)

end MatrixPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
