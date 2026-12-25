module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Board

@[expose] public section

/-! # Access to ordered keys, equality and their generator lists -/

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

structure Access (Γ : Formula.Context α) (b : α → Board) : Prop where
  action : LabelScheme.Actions Γ (fun i => (b i).x.D.base) (fun i => (b i).ρ)
  keys : Archive.Visible Γ (fun i => (b i).key) (fun i => (b i).P.keys)
  equal : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a c : ∀ i, (b (e i)).K, Word Δ (fun i => (b (e i)).key (a i)) →
      Word Δ (fun i => (b (e i)).key (c i)) → Num Δ (fun i => bit (a i = c i))
  gens : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ i, (b (e i)).K, Word Δ (fun i => (b (e i)).key (a i)) →
      PermList Δ (fun i => ((b (e i)).P.gens (a i)).map (b (e i)).x.D.base.action)

variable {b : α → Board}
namespace Access
variable (h : Access Γ b)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Access Δ (fun i => b (e i)) := by
  refine ⟨h.action.pull e inc.port inc.value,h.keys.pull e inc.port inc.value,?_,?_⟩
  · intro γ Λ f r
    exact h.equal (Δ := Λ) (e := e ∘ f)
      ⟨r.port ∘ inc.port,fun j i => (r.value _ _).trans (inc.value j (f i))⟩
  intro γ Λ f r
  exact h.gens (Δ := Λ) (e := e ∘ f)
    ⟨r.port ∘ inc.port,fun j i => (r.value _ _).trans (inc.value j (f i))⟩

theorem lift (n : α → ℕ) : Access (Γ.bindFin n) (fun i => b i.1) :=
  h.pull (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem source : Archive.Visible Γ (fun i => (b i).code) (fun i => (b i).source) := by
  let k := fun i => (b i).P.keys.length
  let l := fun i => List.finRange (b i).n
  let m := fun i : Σ i, Fin (k i) => (l i.1).length
  have n : Num Γ (fun i => (l i).length) :=
    h.action.degree.congr fun i => (List.length_finRange (n := (b i).n)).symm
  apply Archive.Visible.congr (Archive.product (f := fun i => (b i).code)
    (fun i => (b i).P.keys) l (fun _ => id) h.keys.count n ?_)
    (fun _ => List.map_id _)
  apply ((Num.finIndex _ m).put.append (h.keys.entries.liftFin m)).congr
  intro i
  simp only [Board.code,id_eq,l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]

end Access

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
