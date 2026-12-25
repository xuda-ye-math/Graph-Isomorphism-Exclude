module

public import Isomorphism.LogSquared.RelativeRAM.Class.Branch

@[expose] public section

/-! # Discharging every tag except those above both cutoffs -/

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
variable {v : α → Diagram}

theorem adapted (w : Diagram) (r : Native w) (j : Fin w.k)
    (a : (w.F.tags w.ρ j.val).Index) (h : ¬ Short (w.tag j a)) :
    cheapOrder (w.tag j a) → Adapted (w.tag j a) :=
  r.fits j a (Nat.lt_of_not_ge h)

theorem limit (s : Static Γ v) (r : ∀ i, Native (v i)) :
    Num Γ (fun i => (v i).E) :=
  (First.Cap.fixed_power (s.n.add (Num.const _ 2)) 40008).congr fun i => (r i).limit.symm

theorem refinements (s : Static Γ v) (r : ∀ i, Native (v i)) (h : Residual Γ v) :
    Refinements Γ v := by
  intro β Δ e inc j hj _ γ Λ f sub a ha t data screen wide
  have link : Inclusion Γ Λ (e ∘ f) := ⟨sub.port ∘ inc.port,
    fun u i => (sub.value _ _).trans (inc.value u (f i))⟩
  apply branch (t := t) screen (s.width.weaken link) ((limit s r).weaken link)
    (fun i => adapted _ (r _) _ _ (wide i))
  let k := @Subtype.val γ (fun i => ¬ cheapOrder (t i))
  have lift : Inclusion Λ (Λ.reindex k) k := ⟨id,fun _ _ => rfl⟩
  have more : Inclusion Γ (Λ.reindex k) (e ∘ f ∘ k) := ⟨link.port,fun u i => link.value u (k i)⟩
  exact h more (fun i => j (f (k i))) ((hj.weaken sub).reindex k)
    (fun i => a (k i)) (ha.reindex k) (data.pull lift) (screen_pull screen lift)
    (fun i => wide (k i)) (fun i => Nat.lt_of_not_ge i.property)

end GI.LogSquared.Wide.Wire.RelativeClassPlay
end
