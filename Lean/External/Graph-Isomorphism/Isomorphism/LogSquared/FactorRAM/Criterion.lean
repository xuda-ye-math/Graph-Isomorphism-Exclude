module

public import Isomorphism.LogSquared.FactorRAM.Evaluate

@[expose] public section

/-! # Distinguishing the relabelled point by fixed triples -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.FactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.Cascade (allowance capacity)

open GI.Tables.Label.Decode GI.Alternating
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall)
namespace Turning

theorem fits_iff {m : ℕ} (hm : 7 ≤ m) (u : MulAut (Alt m)) (x y : Fin m) :
    fits u x y ↔ decode hm u x = y := by
  obtain ⟨f,rfl⟩ := (conjugation_bijective (show 7 ≤ Nat.card (Fin m) by rwa [Nat.card_fin])).2 u
  rw [decode_conj]
  have hf (i : Fin m) : Corresponds (MulAut.conjNormal (H := Alt m) f) i (f i) := by
    unfold Alt
    rw [conjugation_eq]
    exact of_relabel f i
  obtain ⟨z,rfl⟩ := f.surjective y
  constructor
  · intro h
    by_contra ne
    obtain ⟨a,b,ha,hb⟩ := distinguish hm (show x ≠ z from fun e => ne (congrArg f e))
    exact hb ((hf z _).mpr ((h _ _ _).mp ha))
  intro h
  rw [← h]
  exact fun _ _ _ => hf _ _

theorem iff_bit {p q : α → Prop} (hp : Num Γ (fun i => bit (p i)))
    (hq : Num Γ (fun i => bit (q i))) : Num Γ (fun i => bit (p i ↔ q i)) := by
  apply (bit_eq_num hp hq).congr
  intro i
  by_cases a : p i <;> by_cases b : q i <;> simp [a,b,bit]

end Turning

end GI.LogSquared.Wide.Wire.FactorPlay
end
