module

public import Isomorphism.LogSquared.CoordinateRAM.TupleFix
public import Isomorphism.LogSquared.CoordinateRAM.TranslationGrid
public import Isomorphism.LogSquared.ModelRAM.Covers
public import GIReduce.LogSquared.Coordinates.MatrixRead

@[expose] public section

/-! # Read the natural vector list with the cover's own index order -/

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

theorem naturalFix {F J : Type} [Field F] [Fintype J] [DecidableEq J]
    {k : ℕ} (order : J ≃ Fin k) {H : Subgroup (GL J F)} (g : H) (x : J → F) :
    (unlabel order.symm g.val).mulVec (x ∘ order.symm) = x ∘ order.symm ↔ g • x = x := by
  have h : (unlabel order.symm g.val).mulVec (x ∘ order.symm) = (g • x) ∘ order.symm := by
    change (g.val.val.submatrix order.symm order.symm).mulVec (x ∘ order.symm) = _
    rw [Matrix.submatrix_mulVec_equiv]
    simp only [Equiv.symm_symm,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
    rfl
  rw [h]
  exact ⟨fun e => order.symm.surjective.injective_comp_right e,
    fun e => congrArg (fun y => y ∘ order.symm) e⟩

include s

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem naturalRows : Archive.Visible Γ
    (fun i (x : I i → (B i).K) => packRow (B i).pack (x ∘ (o i).symm))
    (fun i => Readout.rows (B i).table (o i)) := by
  apply Archive.Records.congr s.rows
  intro i
  dsimp only
  rw [Readout.rows,List.map_map]
  apply List.map_congr_left
  intro x _
  simp [Function.comp_def]

omit s in
theorem rowsCard [∀ i, Fintype (B i).K] (i : α) :
    (Readout.rows (B i).table (o i)).length = Fintype.card (I i → (B i).K) := by
  rw [Readout.rows,List.length_map,GI.LogSquared.Classical.Twist.Data.tuples_size,
    Fintype.card_fun,Fintype.card_congr (o i),Fintype.card_fin,
    ← Nat.card_eq_fintype_card,(B i).table.length]

include o in
theorem naturalCount [∀ i, Fintype (B i).K] : Num Γ (fun i => Fintype.card (I i → (B i).K)) := by
  apply s.row_count.congr
  intro i
  rw [Fintype.card_fun,Fintype.card_congr (o i),Fintype.card_fin,
    ← Nat.card_eq_fintype_card,Format.size,(B i).table.length]

end MatrixPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
