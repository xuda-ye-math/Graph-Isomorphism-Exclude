module

public import Isomorphism.LogSquared.RelativeRAM.Class.Split
public import Isomorphism.LogSquared.RelativeRAM.Class.Native
public import Isomorphism.LogSquared.RelativeRAM.Coset.Installed

@[expose] public section

/-! # Reducing the tower obligation to simultaneous failure of both tests -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeClassPlay
open GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.LogSquared.Wide.Wire.RelativeFactorPlay GI.LogSquared.Wide.Wire.RelativeRun
open GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
open GI.RAM.First.Quartic.Inflation GI.RAM.ShortRead

open RelativeCosetPlay

abbrev Access (Γ : Formula.Context α) (t : α → Tag) :=
  Readable Γ (fun i => leaf (t i)) ∧ Ladder.Access Γ t

theorem branch {t : α → Tag} (s : Screen Γ t)
    (b : Num Γ (fun i => cap (t i))) (e : Num Γ (fun i => (t i).E))
    (u : ∀ i, cheapOrder (t i) → Adapted (t i))
    (big : Access (Γ.reindex (@Subtype.val α (fun i => ¬ cheapOrder (t i))))
      (fun i => t i.val)) : Access Γ t := by
  let f := @Subtype.val α (fun i => cheapOrder (t i))
  have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
  have small := screen_pull s inc
  have k : ∀ i, Adapted (t (f i)) := fun i => u (f i) i.property
  have q := order_bit s e
  exact ⟨join q (bottom small k) big.1,both q (read_chain small (b.weaken inc) k) big.2⟩

def Residual (Γ : Formula.Context α) (v : α → Diagram) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (v (e i)).k, Num Δ (fun i => (j i).val) →
    ∀ a : ∀ i, ((v (e i)).F.tags (v (e i)).ρ (j i).val).Index, Num Δ (fun i => (a i).val) →
      let t := fun i => (v (e i)).tag (j i) (a i)
      TagData Δ t → Screen Δ t → (∀ i, ¬ Short (t i)) →
        (∀ i, (t i).E < Nat.card (t i).part) → Access Δ t

end GI.LogSquared.Wide.Wire.RelativeClassPlay
end
