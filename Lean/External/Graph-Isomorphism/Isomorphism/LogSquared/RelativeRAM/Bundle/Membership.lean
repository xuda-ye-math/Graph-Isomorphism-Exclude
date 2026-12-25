module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Marks

@[expose] public section

/-! # Recovering a named subset from membership on the factor numbers -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeBundlePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic
open GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.RAM.First.Affine.Chart.Letters
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.Flags
variable {k j : α → ℕ}

theorem make_name (hk : Num Γ k) (a : ∀ i, Name (k i) (j i))
    (t : Num (Γ.bindFin k) (fun i => bit (i.2 ∈ (a i.1).val))) :
    Word Γ (fun i => nameCode (a i)) := by
  let n := fun i => (Selector.numbers (k i)).n
  apply Cover.Shown.make (A := Selector.numbers ∘ k) (I := fun i => (a i).val)
    (hk.congr fun _ => (Fintype.card_fin _).symm)
  let f := fun i : Σ x, Fin (n x) =>
    (⟨i.1,Fin.cast (Fintype.card_fin _) i.2⟩ : Σ x, Fin (k x))
  apply (t.pull (Δ := Γ.bindFin n) f id (by rintro (_|_) _ <;> rfl)).congr
  intro i
  have he := Selector.slot_numbers (f i).2
  simp only [f,Fin.cast_cast,Fin.cast_refl] at he
  exact congrArg (fun x => bit (x ∈ (a i.1).val)) he.symm

theorem erase_bit (A : ∀ i, Finset (Fin (k i))) (x y : ∀ i, Fin (k i))
    (w : Cover.Shown Γ (Selector.numbers ∘ k) A) (s : Num Γ (fun i => (x i).val))
    (t : Num Γ (fun i => (y i).val)) :
    Num Γ (fun i => bit (y i ∈ (A i).erase (x i))) := by
  have ne := First.Direct.Mask.equal (x := y) (y := x) t s
  have p := Selector.mem_number (n := k) (J := A) w y t
  apply (bit_and (bit_not ne) p).congr
  intro i
  exact congrArg bit (propext (Finset.mem_erase (a := y i) (b := x i) (s := A i)).symm)

theorem erase_slot (hk : Num Γ k) (a : ∀ i, Mark (k i) (j i))
    (w : Word Γ (fun i => markCode (a i))) :
    Word Γ (fun i => nameCode (lower (a i))) := by
  have s := pair_slot (k := k) (j := j) (a := fun i => (a i).val) w
  have u := pair_name (k := k) (j := j) (a := fun i => (a i).val) w
  exact make_name (j := j) hk (fun i => lower (a i))
    (erase_bit (k := fun i => k i.1) (Γ := Γ.bindFin k)
      (fun i => (upper (a i.1)).val) (fun i => slot (a i.1)) Sigma.snd
      (Word.liftFin u k) (s.liftFin k) (Num.finIndex Γ k))

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
