module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockCodes

@[expose] public section

/-! # Obtain all marked letter tests from numerical matrix and vector indices -/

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
open GI.Position.Equalizer GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Affine.Chart GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.ShortRead PrefixRead

def MatrixTests (Γ : Formula.Context α) (x : α → PointBoard) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ k : ∀ i, Heavy (x (e i)).A (x (e i)).w (x (e i)).u,
      Num Δ (fun i => ((x (e i)).numberAt (k i).val).val) →
    ∀ g : ∀ i, ((x (e i)).localChart (k i)).G,
      Num Δ (fun i => Roster.rank ((x (e i)).localChart (k i)).elements (g i)) →
    ∀ v : ∀ i, ((x (e i)).localChart (k i)).I → ((x (e i)).localChart (k i)).F,
      Num Δ (fun i => Roster.rank ((x (e i)).localChart (k i)).vectors (v i)) →
    ∀ t : Bool, Num Δ (fun i => bit (Letters.fixes ((x (e i)).localChart (k i)) t (g i) (v i)))

theorem MatrixTests.letters (f : MatrixTests Γ x) (h : CoverTests Γ x) : FixedLetters Γ x where
  vector := by
    intro β Δ e j g hg v k hv
    have m := (h.pull j).baseRankRead g hg (fun i => (v i).1) k
    have t := f j (fun i => (v i).1) k
      (fun i => (x (e i)).localElement (v i).1 (g i)) m (fun i => (v i).2) hv false
    exact t.congr fun i => congrArg bit (propext
      ((x (e i)).fixedVector (v i).1 (g i) (v i).2).symm)
  form := by
    intro β Δ e j g hg v k hv
    have m := (h.pull j).baseRankRead g hg (fun i => (v i).1) k
    let z := fun i => ((x (e i)).dualName (v i).1).symm (v i).2
    have t := f j (fun i => (v i).1) k
      (fun i => (x (e i)).localElement (v i).1 (g i)) m z
      (hv.congr fun i => (x (e i)).dualCode (v i).1 (v i).2) true
    apply t.congr
    intro i
    have eq := (x (e i)).fixedForm (v i).1 (g i) (z i)
    change (g i ∈ (globalHeavy (x (e i)).D).atForm
      ⟨(v i).1,(x (e i)).dualName (v i).1 (z i)⟩ ↔ _) at eq
    simp only [z,Equiv.apply_symm_apply] at eq
    exact congrArg bit (propext eq.symm)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
