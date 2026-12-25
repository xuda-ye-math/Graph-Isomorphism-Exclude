module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Order

@[expose] public section

/-! # Equality in a quotient from a subgroup membership routine -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCosetPlay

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

structure Readable (Γ : Formula.Context α) (d : α → Domain) : Prop where
  size : Num Γ (fun i => (d i).n)
  list : PermList Γ (fun i => (d i).values.map (d i).act)
  test : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, (d (e i)).G, Scan.Table Δ (fun i => (d (e i)).act (g i)) →
      Num Δ (fun i => bit (g i ∈ (d (e i)).S.group))

variable {d : α → Domain}
namespace Readable
variable (h : Readable Γ d)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Readable Δ (fun i => d (e i)) := by
  refine ⟨h.size.weaken inc,Word.weaken h.list inc,?_⟩
  intro γ Λ f r
  exact h.test (Δ := Λ) (e := e ∘ f)
    ⟨r.port ∘ inc.port,fun j i => (r.value _ _).trans (inc.value j (f i))⟩

theorem lift (n : α → ℕ) : Readable (Γ.bindFin n) (fun i => d i.1) :=
  h.pull (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem length : Num Γ (fun i => (d i).values.length) :=
  h.list.count.congr (fun _ => List.length_map _)

theorem equal (g b : ∀ i, (d i).G)
    (hg : Scan.Table Γ (fun i => (d i).act (g i)))
    (hb : Scan.Table Γ (fun i => (d i).act (b i))) :
    Num Γ (fun i => bit ((d i).label (g i) = (d i).label (b i))) := by
  have r : Scan.Table Γ (fun i => (d i).act ((g i)⁻¹ * b i)) := by
    apply Word.congr ((hg.inv h.size).mul hb h.size)
    intro i
    simp only [map_mul,map_inv]
  apply (h.test (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => (g i)⁻¹ * b i) r).congr
  exact fun i => congrArg bit (propext ((d i).equivalent _ _).symm)

end Readable

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
