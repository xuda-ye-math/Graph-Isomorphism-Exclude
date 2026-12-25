module

public import Isomorphism.LogSquared.CoreRAM.Clock
public import Isomorphism.SingleExponential.Ordinary.Alphabet.Visible

@[expose] public section

/-! # A marked alphabet under the actual caller's allowance -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CoreRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.Simple GI.Tables.Fixed.Recognition

variable {α : Type} {Γ : Formula.Context α} {x : α → Catalogue}
    {scale : ℕ → ℕ} [clock : Clock scale]

theorem Clock.alphabet (d : α → ℕ) (hw : Num Γ (fun i => Clock.work (d i)))
    (hn : Num Γ (fun i => (x i).v.n))
    (hg : Shown Γ (fun i => (x i).v) (fun i => (x i).s))
    (he : ∀ i, EmbedsSym (d i) (x i).v.G)
    (hc : ∀ i, (x i).cap = GI.Enumeration.workScale (d i)) : Catalogue.Display Γ x := by
  unfold Clock.work at hw
  cases h : clock.mode with
  | legacy m =>
    rw [h] at hw
    let _ : Timing m.work := ⟨m,fun _ => le_rfl⟩
    exact Catalogue.display d hw hn hg he hc
  | short main =>
    rw [h] at hw
    refine ⟨hn,hg,_,Cap.fixed_power hw
      (sparseExponent (max 17408 ((2 * GI.CFSG.rootExponent) ^ 2)) 0),?_⟩
    intro i
    exact ((x i).alpha.size main.aut.order (he i))

end GI.LogSquared.CoreRAM
end
