module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreRunBatch

@[expose] public section

/-! # Assemble every action matrix in the selected generator order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq


open GI.RAM.ShortRead

variable {x : α → PointBoard} [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p) (main : ∀ _ : α, CFSG)
    (z : ∀ i, GeneratorCoset (x i).fixedGroup)


open GI.LogSquared.Models GI.LogSquared.Positions.Mixed
variable {F V : α → Type} [∀ i, Field (F i)] [∀ i, AddCommGroup (V i)]
    [∀ i, Module (F i) (V i)] [∀ i, Fact (x i).p.Prime]
    [∀ i, Finite (F i)] [∀ i, Algebra (ZMod (x i).p) (F i)]
    {e n : α → ℕ} (M : ∀ i, LineModel (x i).A (F i) (V i))
    (b : ∀ i, Basis (Fin (n i)) (F i) (V i)) (v w : ∀ i, V i) (t : ∀ i, (x i).upper)
    (c : ∀ _ : α, CoverFacts) (f : ∀ _ : α, PolarFacts)
    (field : ∀ i, Basis (Fin (e i)) (ZMod (x i).p) (F i))


open GI.RAM.First.Affine.Chart GI.RAM.Quartic

def BothActions (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {a : β → α}, Inclusion Γ Δ a →
    ∀ k : ∀ i, (x (a i)).D.lifted.ambient,
      Scan.Table Δ (fun i => (x (a i)).fullAction (k i)) →
      ActionAccess (fun i => field (a i)) (fun i => b (a i)) Δ
        (fun i => ((x (a i)).D.context (M (a i))).action.act (k i)) ∧
      ActionAccess (fun i => field (a i)) (fun i => b (a i)) Δ
        (fun i => (((x (a i)).D.context (M (a i))).action.act (k i)).symm)

variable (g : ∀ i, branch (z i))

variable (hc : Nonunit.Visible Γ field) (hn : Num Γ n)
    (hm : Num Γ (fun i => (x i).points.length))
    (hs : PermList Γ (fun i => (selected (x i) (h i) (main i) (z i)).generators.map (perm z i)))
    (a : BothActions M b field Γ)
include hc hn hm hs a

theorem actionTables :
    Word Γ (fun i => (jobs h main z M b v w t field g i).matrices) := by
  let q := jobs h main z M b v w t field g
  have hl : PermList Γ (fun i => (q i).N.gens.map (q i).act) :=
    Word.congr hs fun i => congrArg (Codec.permutation _).list.put
      (SelectionRAM.internal_numbered (perm z i)
        (selected (x i) (h i) (main i) (z i)).generators).symm
  refine runBatch q hm hl ?_
  intro β Δ e inc k hk
  have read := a inc (fun i => inclusion (x (e i)) (z (e i)) (k i).val) hk
  exact imageAt (x := fun i => x (e i)) (fun i => h (e i)) (fun i => main (e i))
    (fun i => z (e i)) (fun i => M (e i)) (fun i => b (e i)) (fun i => v (e i))
    (fun i => w (e i)) (fun i => t (e i)) (fun i => field (e i)) (fun i => g (e i))
    (hc.weaken inc) (hn.weaken inc) k read.1 read.2

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
