module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreAgainst

@[expose] public section

/-! # Obtain both annihilator lists without an arbitrary basis choice -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Positions GI.RAM.ShortRead
variable {G : α → Type} [∀ i, Group (G i)]

variable {I : α → Type} (A : ∀ i, Named (G i) (I i))
    (B : ∀ i, (A i).Catalogue)
    (v : ∀ i, (A i).Vectors → Bits) (f : ∀ i, (A i).Forms → Bits)
    (x : ∀ i, (A i).Frame)

def ReadsPairing (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (y : ∀ i, (A (e i)).Vectors) (z : ∀ i, (A (e i)).Forms),
      Word Δ (fun i => v (e i) (y i)) → Word Δ (fun i => f (e i) (z i)) →
      Num Δ (fun i => bit ((A (e i)).orthogonal (y i) (z i)))

def ShownFrame (Γ : Formula.Context α) : Prop :=
  Archive.Visible Γ v (fun i => (x i).1) ∧ Archive.Visible Γ f (fun i => (x i).2)

open scoped _root_.Classical in
theorem listedFrame (allV : Archive.Visible Γ v (fun i => (B i).vectors))
    (allF : Archive.Visible Γ f (fun i => (B i).forms))
    (pair : ReadsPairing A v f Γ) (h : ShownFrame A v f x Γ) :
    ShownFrame A v f (fun i => (A i).listedDual (B i) (x i)) Γ := by
  constructor
  · exact against allV h.2
      (fun i y => decide (y.2 ∈ ((A i).dual (x i) y.1).dualCoannihilator))
      (fun i => (A i).orthogonal)
      (fun i y => decide_eq_true_iff.trans ((A i).vector_iff (x i) y)) pair
  exact against allF h.1
    (fun i y => decide (y.2 ∈ ((A i).primal (x i) y.1).dualAnnihilator))
    (fun i y z => (A i).orthogonal z y)
    (fun i y => decide_eq_true_iff.trans ((A i).form_iff (x i) y))
    (fun inc y z hy hz => pair inc z y hz hy)

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
