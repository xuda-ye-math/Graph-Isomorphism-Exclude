module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Nested

@[expose] public section

/-! # Recovering each aligned cell over its faithful stabilizer -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

open GI.RAM.First.Quartic GI.RAM.ShortRead
open GI.Graph.FirstPlans.Frame.Layers (columns header)
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

theorem clipped (a b : ∀ i, Fin (y i).degree)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => (Work.inner (p i) (y i)).reply
      (Work.restricted (p i) (y i) (a i) (b i))) := by
  let A := fun i => Work.aligned (p i) (y i)
  have c := Focus.grid_cell (R := fun i => (p i).x.D.base) (M := fun i => (A i).adjusted)
    h.size h.degree h.shifted a b ha hb
  have action : LabelScheme.Actions Γ (fun i => (p i).x.D.base) (fun i => (y i).layer.action) :=
    ⟨h.size,h.seen.parents,h.seen.induced⟩
  exact GI.Quartic.TableRAM.Primitive.Labelled.Clusters.Clip.reply action
    (fun i => (y i).a) h.row (fun i => (A i).adjusted (a i) (b i)) c

theorem restricted : Word Γ (fun i => Focus.grid (Work.localScope (p i) (y i)).base
    (Work.restricted (p i) (y i))) := by
  let q := fun i => (y i).degree
  let m := fun i : Σ i, Fin (q i) => q i.1
  have f := h.pull (e := Sigma.fst) (Δ := Γ.bindFin q) ⟨some,fun _ _ => rfl⟩
  have g := f.pull (e := Sigma.fst) (Δ := (Γ.bindFin q).bindFin m) ⟨some,fun _ _ => rfl⟩
  apply Focus.grid_word (R := fun i => (Work.localScope (p i) (y i)).base)
    (M := fun i => Work.restricted (p i) (y i)) h.degree
  exact g.clipped (fun i => i.1.2) Sigma.snd ((Num.finIndex Γ q).liftFin m)
    (Num.finIndex _ m)

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
