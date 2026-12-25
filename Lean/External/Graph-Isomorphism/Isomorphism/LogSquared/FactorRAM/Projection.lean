module

public import Isomorphism.LogSquared.FactorRAM.Forward

@[expose] public section

/-! # Displaying a faithful simple action from the two endpoint lists -/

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

open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.Large.Linear.Engine.Order (binary_order)
open GI.Height.Compute

namespace Display
variable {d s : α → ℕ} {H : α → Type} [∀ i, Group (H i)]
    (u : ∀ i, Joint.Section (d i) (s i) (H i)) (w : ∀ i, (u i).Seed)

theorem visible (hn : Num Γ s)
    (hl : PermList Γ (fun i => (u i).factor.lower.map (u i).base.action))
    (hg : PermList Γ (fun i => (w i).gens.map (u i).upperBase.action)) :
    Num Γ (fun i => (image (u i) (w i)).n) ∧
    PermList Γ (fun i => (w i).generators.map (image (u i) (w i)).act) := by
  let v := fun i => input (u i) (w i)
  have ht : PermList Γ (fun i => (w i).groupGens.map (v i).act) :=
    Word.congr hg (fun i => congrArg (Codec.permutation (s i)).list.put
      (high (u i) (w i)).symm)
  have hb : PermList Γ (fun i => (w i).groupLow.map (v i).act) :=
    Word.congr hl (fun i => congrArg (Codec.permutation (s i)).list.put
      (low (u i) (w i)).symm)
  obtain ⟨degree,tables⟩ := Enumerate.forward (Γ := Γ) v (fun i => (w i).groupGens)
    (fun i => inside_generates _ _ (w i).generated) (T := fun i => ↥(w i).T)
    (fun i => Factors.projection (w i)) (fun i => Factors.seed_onto (w i))
    (fun i => (w i).groupLow) (fun i => (w i).groupLow_exact) hn ht hb
  exact ⟨degree,Word.congr tables (fun i => congrArg
    (Codec.permutation (image (u i) (w i)).n).list.put (projected (u i) (w i)).symm)⟩

end Display

end GI.LogSquared.Wide.Wire.FactorPlay
end
